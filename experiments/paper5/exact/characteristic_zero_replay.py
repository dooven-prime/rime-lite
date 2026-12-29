"""Independent characteristic-zero rank replay for Paper V v3.0.
Usage: python -B experiments/paper5/exact/characteristic_zero_replay.py [--out run.json]
Requires numpy and sympy. Reuses the original package's embedded core data and
modular certificate; every upper bound is verified over Q, not modulo p.
"""
import sys, importlib.util, itertools, math, json, argparse, hashlib, re
from sympy import isprime
from pathlib import Path
import numpy as np
from sympy.polys.matrices import DomainMatrix
from sympy import ZZ
PACKAGE = Path(__file__).resolve().parents[1]
ROOT = PACKAGE.parents[1]


def require(condition, message):
    if not condition:
        raise ValueError(message)


parser=argparse.ArgumentParser()
parser.add_argument('package',nargs='?',type=Path,default=PACKAGE)
parser.add_argument('--out',type=Path,default=ROOT/'output/paper5-v3/characteristic-zero.run.json')
parser.add_argument('--repo-data',type=Path,help='Optional frozen RepoData.lean for generator identity verification')
args=parser.parse_args()
p=args.package/'exact/rubik_depth_separation_audit.py'
cert_path=args.package/'results/rubik_depth_separation_certificate.json' 
retained_path=args.package/'results/characteristic_zero_certificate.v3.json'
protected = [p, cert_path, retained_path, Path(__file__)]
if args.repo_data:
    protected.append(args.repo_data)
require(args.out.resolve() not in {path.resolve() for path in protected},
        'runtime output must not overwrite retained evidence or source inputs')
spec=importlib.util.spec_from_file_location('audit',p); a=importlib.util.module_from_spec(spec);spec.loader.exec_module(a)
# Pair matrices over Z[omega].
def mm(A,B):
    if A.size and B.size:
        require(3*A.shape[-1]*int(np.max(np.abs(A)))*int(np.max(np.abs(B))) < 2**60,
                'matrix arithmetic bound')
    x,y=A; u,v=B
    xu=x@u; yv=y@v
    return np.array([xu-yv,x@v+y@u-yv],dtype=np.int64)
def pair(M):
    out=np.zeros((2,*M.shape),dtype=np.int64)
    for ij in np.ndindex(M.shape):
        x=M[ij]; out[(slice(None),*ij)]=x if isinstance(x,tuple) else (int(x),0)
    return out
G0=a.core_generators(); masks={}; U={}; Q={}
if args.repo_data:
    s=args.repo_data.read_text(encoding='utf-8')
    for b in a.BLOCKS:
        raw=s.split('def '+b+' :',1)[1].split('\ndef ',1)[0]
        rows=[list(map(int,row.split(','))) for row in re.findall(r'!\[([0-9, ]+)\]',raw)]
        require(rows==a.DATA_JSON[b],f'generator data mismatch: {b}')
    print('all four generator tables match supplied RepoData.lean',flush=True)
for b in a.BLOCKS:
    n=a.N[b]; eye=np.array([np.eye(n,dtype=np.int64),np.zeros((n,n),dtype=np.int64)])
    for g in range(18):
        inv=g if g%3==2 else g+(1 if g%3==0 else -1)
        require(np.array_equal(mm(pair(G0[b][g]),pair(G0[b][inv])),eye),
                f'inverse relation failed: {b}, generator {g}')
print('exact inverse relations verified',flush=True)
for b in a.BLOCKS:
    data=a.DATA_JSON['DATA'][b]; n=a.N[b]
    cv=lambda rows:np.array([[a.z3_to_w(x) if b=='co' else (x,0) for x in row] for row in rows],dtype=np.int64).transpose(2,0,1)
    B,C=cv(data['B']),cv(data['C']); K=data['K']; eye=np.array([np.eye(n,dtype=np.int64)*K,np.zeros((n,n),dtype=np.int64)])
    require(np.array_equal(mm(B,C),eye) and np.array_equal(mm(C,B),eye),
            f'invalid spectral basis or inverse: {b}')
    require(96 % K == 0, f'spectral scaling is not integral: {b}')
    U[b]=[mm(C,mm(pair(g),B))*(96//K) for g in G0[b]]
    div=4 if b=='co' else 2
    masks[b]=[np.array([j for j in range(n) if data['DQ'][j]//div==a.DATA_JSON['p9QInt'][s] and data['DH'][j]//div==a.DATA_JSON['p9HInt'][s]],dtype=int) for s in range(9)]
    require(sorted(np.concatenate(masks[b]).tolist())==list(range(n)),
            f'spectral sectors do not partition the core: {b}')
    require(np.array_equal(sum(U[b][g] for g in range(18) if g%3==2),np.array([np.diag(np.array(data['DH'])*96*6//(div*3)),np.zeros((n,n),dtype=np.int64)])),
            f'half-turn spectral diagonalization failed: {b}')
    require(np.array_equal(sum(U[b][g] for g in range(18) if g%3!=2),np.array([np.diag(np.array(data['DQ'])*96*12//(div*6)),np.zeros((n,n),dtype=np.int64)])),
            f'quarter-turn spectral diagonalization failed: {b}')
require(all(value != 0 for value in a.DATA_JSON['p9HInt']),
        'half-turn sector-return scalars must be nonzero')
# choose modular independent rows, then prove exact upper with integer annihilator.
# Exact nullspace of selected rows in realification of Q(omega).
pmod=1000003; root=499501
require(isprime(pmod) and (root*root+root+1)%pmod==0,
        'invalid modular field or cube-root specialization')
stats={'candidates':0,'exact_null_tests':0,'largest_annihilator_coeff':0}
def rank_basis(vectors,n):
    if n==0 or len(vectors)==0:return []
    A=np.asarray(vectors,dtype=np.int64).reshape(-1,2,n)
    A=A[np.any(A!=0,axis=(1,2))]
    if len(A)==0:return []
    # no effect on exact spans: primitive integer scale
    gcd=np.gcd.reduce(np.abs(A.reshape(len(A),-1)),axis=1); A=A//gcd[:,None,None]
    A=np.unique(A,axis=0)
    require((1+root)*int(np.max(np.abs(A))) < 2**62, 'modular row arithmetic bound')
    E=a.Ech(n); chosen=[]
    for i,x in enumerate(A):
        if E.add((x[0]+root*x[1])%pmod,pmod): chosen.append(i)
        if len(chosen)==n:break
    S=A[chosen]; r=len(chosen); stats['candidates']+=len(A)
    if r<n:
        # Realification: multiplication of rows by omega yields (-b,a-b).
        R=np.concatenate([S.reshape(r,2*n),np.concatenate([-S[:,1],S[:,0]-S[:,1]],axis=1)],axis=0)
        D=DomainMatrix.from_list(R.tolist(),ZZ)
        N=D.nullspace().to_Matrix()
        require(N.rows==2*(n-r),f'wrong rational nullity: {(n,r,N.rows)}')
        for row in N.tolist():
            row=[int(x) for x in row]; g=math.gcd(*row); row=[x//g for x in row]; mx=max(map(abs,row));stats['largest_annihilator_coeff']=max(stats['largest_annihilator_coeff'],mx)
            vals=A.reshape(-1,2*n)
            typ=np.int64 if mx*int(np.max(np.abs(vals)))*2*n < 2**62 else object
            require(not np.any(vals.astype(typ)@np.array(row,dtype=typ)),
                    f'exact upper bound failed: {(n,r)}')
            stats['exact_null_tests']+=len(vals)
    return [x for x in S]
# For speed use spectral-basis rectangular corner blocks.
blocks=a.BLOCKS
shapes={(i,j):[(len(masks[b][i]),len(masks[b][j])) for b in blocks] for i in range(9) for j in range(9)}
def pack(M): return np.concatenate([x.reshape(2,-1) for x in M],axis=1)
def unpack(v,i,j):
    out=[]; pos=0
    for x,y in shapes[i,j]:out.append(v[:,pos:pos+x*y].reshape(2,x,y));pos+=x*y
    return out
def ncorner(i,j):return sum(x*y for x,y in shapes[i,j])
T={(i,k,g):[U[b][g][:,masks[b][i]][:,:,masks[b][k]] for b in blocks] for i,k,g in itertools.product(range(9),range(9),range(18))}
C={(i,j):([pack([np.array([np.eye(x,dtype=np.int64),np.zeros((x,x),dtype=np.int64)]) for x,y in shapes[i,j]])] if i==j else []) for i,j in shapes}
profiles={f'S{i+1}<-S{j+1}':[len(C[i,j])] for i,j in shapes}
route_profiles=profiles
carrier_profiles={f'S{i+1}<-S{j+1}':{b: [1 if i==j and len(masks[b][i]) else 0] for b in blocks} for i,j in shapes}


def s4_functional(vector):
    real = [1, -2, 2, -1, 1, 0, 0, -1]
    omega = [0, 0, 0, 0, 2, 0, 0, -2]
    x, y = [[int(value) for value in row] for row in vector]
    return [
        sum(a*c - b*d for a, b, c, d in zip(real, omega, x, y)),
        sum(a*d + b*c - b*d for a, b, c, d in zip(real, omega, x, y)),
    ]


require(masks['ep'][3].tolist()==[7,8] and masks['co'][3].tolist()==[3,4],
        'S4 hyperplane basis convention differs')
for d in range(1,4):
    new={}
    for i,j in shapes:
        vs=[]
        for k in range(9):
            for x in C[k,j]:
                M=unpack(x,k,j)
                for g in range(18):
                    vs.append(pack([mm(A,B) for A,B in zip(T[i,k,g],M)]))
        new[i,j]=rank_basis(vs,ncorner(i,j)); profiles[f'S{i+1}<-S{j+1}'].append(len(new[i,j]))
    C=new
    for (i,j),vs in C.items():
        k=f'S{i+1}<-S{j+1}'; pos=0
        for b,(x,y) in zip(blocks,shapes[i,j]):
            carrier_profiles[k][b].append(len(rank_basis([v[:,pos:pos+x*y] for v in vs],x*y)));pos+=x*y
    if d==2:
        S=np.array(C[3,3]);n=8;rnk=len(S)
        require(rnk==7 and all(s4_functional(v)==[0,0] for v in S),
                'S4 depth-two hyperplane relation failed')
        R=np.concatenate([S.reshape(rnk,2*n),np.concatenate([-S[:,1],S[:,0]-S[:,1]],axis=1)],axis=0)
        N=DomainMatrix.from_list(R.tolist(),ZZ).nullspace().to_Matrix()
        annihilators=[]
        for row in N.tolist():
            row=[int(x) for x in row];g=math.gcd(*row);annihilators.append([x//g for x in row])
        print('S4 depth-two rational annihilators (a coordinates then b coordinates):',annihilators,flush=True)
    if d==3:
        s4_released = next((s4_functional(v) for v in C[3,3]
                            if s4_functional(v)!=[0,0]), None)
        require(s4_released is not None, 'S4 hyperplane relation persists at depth three')
    print('depth' ,d,'sum',sum(map(len,C.values())), 'S4',profiles['S4<-S4'], 'stats',stats,flush=True)
cert=json.loads(cert_path.read_text(encoding='utf-8'))
require(all(v==cert['pairs'][k]['r'][:4] for k,v in profiles.items()),
        'characteristic-zero routed profiles differ from modular regression')
# Exact upper at all depths by carrier dimensions and S1 trivial action.
for b in blocks:
    for g in range(18):
        ix=masks[b][0]; M=U[b][g][:,ix][:,:,ix]
        require(np.array_equal(M,np.array([96*np.eye(len(ix),dtype=np.int64),np.zeros((len(ix),len(ix)),dtype=np.int64)])),
                f'S1 trivial-scalar lock failed: {b}, generator {g}')
        for i in range(1,9):
            require(not T[i,0,g][blocks.index(b)].any() and not T[0,i,g][blocks.index(b)].any(),
                    f'S1 has a nonzero inter-sector block: {b}, generator {g}')
for (i,j),basis in C.items():
    require(len(basis)==(1 if i==j==0 else ncorner(i,j)) or (not basis and (i==0 or j==0)),
            f'depth-three carrier bound not attained: {(i,j)}')
print('all 81 profiles match; exact core upper bounds (S1 trivial lock) reached at depth 3; sum 379',flush=True)
require(all(v[b]==cert['pairs'][k]['carrier_block_ranks'][b][:4] for k,v in carrier_profiles.items() for b in blocks),
        'characteristic-zero carrier profiles differ from modular regression')
require(sum(map(len,C.values()))==379, 'wrong routed saturation dimension')
print('all carrier projection profiles match',flush=True)

sh=[(a.N[b],a.N[b]) for b in blocks]; n=sum(x*y for x,y in sh)
def unflat(v):
    out=[]; pos=0
    for x,y in sh:out.append(v[:,pos:pos+x*y].reshape(2,x,y));pos+=x*y
    return out
X=[[pair(G0[b][g])-pair(G0[b][g+1]) for b in blocks] for g in range(0,18,3)]
def rank_fast(vectors,n):
    if n==0 or not len(vectors):return []
    A0=np.asarray(vectors,dtype=np.int64).reshape(-1,2,n);A0=A0[np.any(A0!=0,axis=(1,2))]
    if not len(A0):return []
    keep=np.any(A0!=0,axis=(0,1)); A=A0[:,:,keep]; k=A.shape[2]
    gcd=np.gcd.reduce(np.abs(A.reshape(len(A),-1)),axis=1); A=A//gcd[:,None,None];A=np.unique(A,axis=0)
    require((1+root)*int(np.max(np.abs(A))) < 2**62, 'modular Lie-row arithmetic bound')
    E=a.Ech(k); chosen=[]
    for i,x in enumerate(A):
        if E.add((x[0]+root*x[1])%pmod,pmod):chosen.append(i)
        if len(chosen)==k:break
    S=A[chosen];r=len(chosen)
    if r<k:
        R=np.concatenate([S.reshape(r,2*k),np.concatenate([-S[:,1],S[:,0]-S[:,1]],axis=1)],axis=0)
        D=DomainMatrix.from_list(R.tolist(),ZZ).to_sparse(); N=D.nullspace().to_Matrix()
        require(N.rows==2*(k-r),f'wrong rational Lie nullity: {(k,r,N.rows)}')
        vals=A.reshape(-1,2*k)
        for row in N.tolist():
            row=[int(x) for x in row]; g=math.gcd(*row);row=[x//g for x in row];mx=max(map(abs,row))
            typ=np.int64 if mx*int(np.max(np.abs(vals)))*2*k<2**62 else object
            require(not np.any(vals.astype(typ)@np.array(row,dtype=typ)),
                    f'exact Lie upper bound failed: {(k,r)}')
    out=np.zeros((r,2,n),dtype=np.int64);out[:,:,keep]=S
    return list(out)
BC={}
for b in blocks:
    dat=a.DATA_JSON['DATA'][b]; cv=lambda rows:np.array([[a.z3_to_w(x) if b=='co' else (x,0) for x in row] for row in rows],dtype=np.int64).transpose(2,0,1)
    BC[b]=(cv(dat['B']),cv(dat['C'])*(96//dat['K']))
def spectral(M):return [mm(BC[b][1],mm(m,BC[b][0])) for b,m in zip(blocks,M)]
L=rank_fast([pack(x) for x in X],n); dims=[]; lie_profiles={f'S{i+1}<-S{j+1}':[] for i,j in shapes}
for d in range(1,8):
    dims.append(len(L));print('Lie depth',d,'dim',len(L),flush=True)
    M=[spectral(unflat(v)) for v in L]
    for i,j in shapes:
        rows=[pack([m[:,masks[b][i]][:,:,masks[b][j]] for b,m in zip(blocks,NM)]) for NM in M]
        lie_profiles[f'S{i+1}<-S{j+1}'].append(len(rank_fast(rows,ncorner(i,j))))
    if d==7:break
    vs=list(L)
    for v in L:
        m=unflat(v)
        for x in X:vs.append(pack([mm(u,w)-mm(w,u) for u,w in zip(x,m)]))
    L=rank_fast(vs,n)
require(dims==cert['global']['lie_filt_dims'], 'global Lie dimensions differ from modular regression')
require(all(v==cert['pairs'][k]['lie_corner_filt'] for k,v in lie_profiles.items()),
        'characteristic-zero Lie corners differ from modular regression')
print('exact Lie and all 81 corner profiles match',flush=True)
require(dims[-1]==dims[-2]==122, 'Lie closure did not stabilize at depth six')
# The Lie filtration is nested by construction; equality at 6 and 7 proves closure.
# For the routed spaces, positive scalar half-turn returns were verified by
# exact diagonalization above. The full carrier upper bound, refined by the
# common trivial scalar action at S1, is attained at depth 3.
# Joint spectral projections are polynomials in the two averaging operators;
# hence all routed corners belong to the generated associative algebra, and
# the 379-dimensional direct sum at depth 3 exhausts its carrier upper bound.
res={'field':'Q(omega), omega^2+omega+1=0; complex-linear dimensions via extension of scalars',
     'verifier_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
     'source_script_sha256':hashlib.sha256(p.read_bytes()).hexdigest(),
     'original_certificate_sha256':hashlib.sha256(cert_path.read_bytes()).hexdigest(),
     'repo_data_sha256':hashlib.sha256(args.repo_data.read_bytes()).hexdigest() if args.repo_data else None,
     'rank_method':'modular minor lower bound plus exact rational nullspace upper bound; integer overflow bounds checked',
     'route_profiles_d0_to_d3':route_profiles,'carrier_profiles_d0_to_d3':carrier_profiles,
     'route_total_dims':[sum(v[d] for v in route_profiles.values()) for d in range(4)],
     'route_saturation_dimension':379,'s4_d2_annihilators':annihilators,
     's4_hyperplane':{'ep_basis_columns_one_based':[8,9],
                      'co_basis_columns_one_based':[4,5],
                      'coefficient_convention':'sqrt(-3) = 1 + 2 omega',
                      'depth_two_verified':True,
                      'depth_three_primitive_basis_value':s4_released},
     'global_lie_dims_d1_to_d7':dims,'lie_corner_profiles_d1_to_d7':lie_profiles,
     'route_rank_checks':stats,'comparison':'all reported route, carrier and Lie corner profiles match original certificate'}
args.out.parent.mkdir(parents=True,exist_ok=True)
args.out.write_text(json.dumps(res,indent=2,sort_keys=True)+'\n',encoding='utf-8',newline='\n')
print('certificate written:',args.out,flush=True)
