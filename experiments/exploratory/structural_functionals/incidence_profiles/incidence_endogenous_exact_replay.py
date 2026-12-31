#!/usr/bin/env python3
"""Exact core-carrier replay for axes02_qt. Python integers in Z[zeta_3,sqrt(5)].
Input: Paper VII v3 archive RepoData.lean, or path to this source file.
Core CP/EP are repeated 8/12 times in 228-dimensional representation.
"""
import argparse, collections, hashlib, itertools, json, math, re, tarfile
from pathlib import Path
import numpy as np
from fractions import Fraction

# coefficients in basis 1,zeta,sqrt(5),zeta*sqrt(5)
def coeff_products(i,j):
    a,b=(i%2+j%2),(i//2+j//2)
    c=5 if b==2 else 1
    b%=2
    return [(2*b+a,c)] if a<2 else [(2*b,-c),(2*b+1,-c)]
RULE={(i,j):coeff_products(i,j) for i in range(4) for j in range(4)}
def matzero(n): return np.zeros((4,n,n),dtype=object)
def scalar(n,x):
    a=matzero(n)
    for k,c in enumerate(x): a[k]=np.eye(n,dtype=object)*c
    return a
def mm(a,b):
    o=matzero(a.shape[1]); ia=[i for i in range(4) if np.any(a[i])]; ib=[i for i in range(4) if np.any(b[i])]
    for i in ia:
        for j in ib:
            p=a[i]@b[j]
            for k,c in RULE[i,j]: o[k]+=c*p
    return o
def sm(a,b):
    o=[0]*4
    for i,u in enumerate(a):
        if u:
            for j,v in enumerate(b):
                if v:
                    for k,c in RULE[i,j]: o[k]+=c*u*v
    return tuple(o)
def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def tr(a): return tuple(sum(np.diag(x)) for x in a)
def nonzero(a): return bool(np.any(a))
def adj(a):
    b=a.transpose(0,2,1).copy();b[0]-=b[1];b[1]*=-1;b[2]-=b[3];b[3]*=-1
    return b
def rank(a):
    # fraction-free elimination over the integral domain; integer content reduction only
    rows=[[tuple(int(a[k,i,j]) for k in range(4)) for j in range(a.shape[2])] for i in range(a.shape[1])]
    r=0
    for c in range(a.shape[2]):
        pivot=next((i for i in range(r,len(rows)) if any(rows[i][c])),None)
        if pivot is None: continue
        rows[r],rows[pivot]=rows[pivot],rows[r];p=rows[r][c]
        for i in range(r+1,len(rows)):
            q=rows[i][c]
            if not any(q): continue
            rows[i]=[sub(sm(p,x),sm(q,y)) for x,y in zip(rows[i],rows[r])]
            g=math.gcd(*(x for v in rows[i] for x in v))
            if g>1: rows[i]=[tuple(x//g for x in v) for v in rows[i]]
        r+=1
    return r

def read_data(path):
    if tarfile.is_tarfile(path):
        with tarfile.open(path) as f: raw=f.extractfile('lean/RubikSpectralCert/RepoData.lean').read()
    else: raw=Path(path).read_bytes()
    text=raw.decode(); data={}
    for tag in ('cp','co','ep','eo'):
        s=text.split('def '+tag+' :',1)[1].split('\ndef ',1)[0]
        rows=re.findall(r'!\[([\d, ]+)\]',s)
        data[tag]=[list(map(int,r.split(','))) for r in rows]
        assert len(data[tag])==18
    return data,hashlib.sha256(raw).hexdigest()

def gens(data,tag):
    n=8 if tag in ('cp','co') else 12
    out=[]
    for g in range(18):
        a=matzero(n); perm=data['cp' if tag in ('cp','co') else 'ep'][g]
        for j,i in enumerate(perm):
            e=data[tag][g][j] if tag in ('co','eo') else 0
            if tag=='co' and e==2: a[0,i,j]=-1;a[1,i,j]=-1
            elif tag=='co' and e==1: a[1,i,j]=1
            elif tag=='eo' and e==1: a[0,i,j]=-1
            else:a[0,i,j]=1
        assert np.array_equal(mm(a,adj(a)),scalar(n,(1,0,0,0)))
        out.append(a)
    for g in range(18):
        if g%3!=2: assert np.array_equal(adj(out[g]),out[g+1 if g%3==0 else g-1])
    return out

ROOTS=[(8,0,0,0),(5,0,1,0),(6,0,0,0),(4,0,0,0),(5,0,-1,0),(2,0,0,0),(0,0,0,0)]
CANON=[(12,6),(10,6),(10,4),(6,6),(4,6),(6,4),(8,2),(0,6),(4,2)]
def lagrange(S,roots):
    n=S.shape[1];P=[];D=[]
    annih=scalar(n,(1,0,0,0))
    for r in roots: annih=mm(annih,S-scalar(n,r))
    assert not nonzero(annih)
    for i,r in enumerate(roots):
        p=scalar(n,(1,0,0,0)); d=(1,0,0,0)
        for j,s in enumerate(roots):
            if i!=j:p=mm(p,S-scalar(n,s));d=sm(d,sub(r,s))
        assert any(d); assert np.array_equal(mm(p,p),mm(p,scalar(n,d)))
        assert np.array_equal(adj(p),p)
        P.append(p);D.append(d)
    for i,j in itertools.combinations(range(len(P)),2):assert not nonzero(mm(P[i],P[j]))
    return P,D

def divide_real(a,b):
    assert a[1]==a[3]==b[1]==b[3]==0
    d=b[0]**2-5*b[2]**2
    return Fraction(a[0]*b[0]-5*a[2]*b[2],d),Fraction(a[2]*b[0]-a[0]*b[2],d)

def main():
    p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('--out',type=Path,default=Path('incidence_endogenous_exact_certificate.json'));a=p.parse_args()
    data,digest=read_data(a.source); family=[g for g in range(18) if g//6!=1 and g%3!=2]; faces=family[::2]
    mult={'cp':8,'ep':12,'co':1,'eo':1}; dims=[0]*7; can_dims=[0]*9; overlap=[[(Fraction(0),Fraction(0)) for j in ROOTS] for i in CANON]; F={}; ranks={};carrier_dims={}
    for tag,m in mult.items():
        G=gens(data,tag); n=G[0].shape[1]; S=sum(G[g] for g in family); assert np.array_equal(S,adj(S));P,D=lagrange(S,ROOTS)
        ds=[rank(q) for q in P];assert sum(ds)==n;carrier_dims[tag]=ds
        for i,x in enumerate(ds):
            assert divide_real(tr(P[i]),D[i])==(x,0);dims[i]+=m*x
        # canonical frame exact joint projection numerators
        Q,Qd=lagrange(sum(G[g] for g in range(18) if g%3!=2),[(r,0,0,0) for r in (0,4,6,8,10,12)])
        H,Hd=lagrange(sum(G[g] for g in range(18) if g%3==2),[(r,0,0,0) for r in (2,4,6)])
        for i,(q,h) in enumerate(CANON):
            qi=(0,4,6,8,10,12).index(q);hi=(2,4,6).index(h); u=mm(Q[qi],H[hi]);den=sm(Qd[qi],Hd[hi]);assert np.array_equal(u,mm(H[hi],Q[qi]));r=rank(u);can_dims[i]+=m*r
            for j in range(7):
                x=divide_real(tr(mm(u,P[j])),sm(den,D[j]));old=overlap[i][j];overlap[i][j]=tuple(y+m*z for y,z in zip(old,x))
        for g in faces:
            X=G[g]-adj(G[g]);
            for i,j in itertools.permutations(range(7),2):
                f=mm(mm(P[i],X),P[j]);F[tag,g,i,j]=f;ranks[tag,g,i,j]=rank(f)
    assert dims==[21,26,84,31,26,32,8];assert can_dims==[20,2,39,26,1,39,66,8,27]
    assert [tuple(map(sum,zip(*row))) for row in overlap]==[(d,0) for d in can_dims]
    assert [tuple(map(sum,zip(*row))) for row in zip(*overlap)]==[(d,0) for d in dims]
    stats=collections.Counter(); bypair={}; bytriple=collections.defaultdict(collections.Counter); signatures=collections.Counter(); route_tables={}; common_support=None
    for g,h in itertools.product(faces,repeat=2):
        cnt=collections.Counter(); table={}
        for i,k,j in itertools.product(range(7),repeat=3):
            if i==k or k==j:continue
            A={c for c in mult if ranks[c,g,i,k]};B={c for c in mult if ranks[c,h,k,j]}
            if not A or not B:continue
            ra=sum(mult[c]*ranks[c,g,i,k] for c in A);rb=sum(mult[c]*ranks[c,h,k,j] for c in B)
            assert ra<=dims[k] and rb<=dims[k]
            nzero=any(nonzero(mm(F[c,g,i,k],F[c,h,k,j])) for c in A&B)
            kind='nonzero' if nzero else ('carrier_forced_zero' if not A&B else 'within_carrier_zero')
            prot=ra==dims[k] or rb==dims[k]
            rank_sum=ra+rb>dims[k]
            local_rank_sum=any(ranks[c,g,i,k]+ranks[c,h,k,j]>carrier_dims[c][k] for c in A&B)
            if prot or rank_sum or local_rank_sum: assert nzero
            table[f'{i},{k},{j}']={'kind':kind,'rank_a':ra,'rank_b':rb,'carrier_a':sorted(A),'carrier_b':sorted(B),'nonzero_product_carriers':sorted(c for c in A&B if nonzero(mm(F[c,g,i,k],F[c,h,k,j])))}
            for key in (cnt,stats,bytriple[i,k,j]):
                key['supported']+=4;key[kind]+=4;key['protected']+=4*prot
                key['rank_sum_protected']+=4*rank_sum;key['carrier_rank_sum_protected']+=4*local_rank_sum
            signatures[(dims[i],dims[k],dims[j],ra,rb,kind,prot)]+=4
        bypair[f'{g},{h}']=dict(cnt);route_tables[f'{g},{h}']=table
        if common_support is None: common_support=set(table)
        else: assert set(table)==common_support
    print('dimensions',dims,'carrier dims',carrier_dims);print('counts',dict(stats));print('face-pair counts',bypair)
    assert all(stats[k]==v for k,v in {'supported':1664,'nonzero':576,'carrier_forced_zero':256,'within_carrier_zero':832,'protected':0,'rank_sum_protected':64}.items())
    for g,h in itertools.product(faces,repeat=2):
        c=bypair[f'{g},{h}']; z=6 if g==h else (14 if g//6==h//6 else 24)
        assert c['supported']==104 and c['carrier_forced_zero']==16 and c['within_carrier_zero']==4*(z-4)
    # Compare the whole support/survival masks, not merely their cardinalities.
    survival={}; zero_mechanisms={}
    for pair,table in route_tables.items():
        g,h=map(int,pair.split(',')); kind='same' if g==h else ('opposite' if g//6==h//6 else 'perpendicular')
        live={key for key,row in table.items() if row['kind']=='nonzero'}
        mechanisms={key:row['kind'] for key,row in table.items() if row['kind']!='nonzero'}
        if kind in survival: assert live==survival[kind] and mechanisms==zero_mechanisms[kind]
        else: survival[kind]=live;zero_mechanisms[kind]=mechanisms
    assert survival['perpendicular'] < survival['opposite'] < survival['same'] < common_support
    assert list(map(lambda k:len(survival[k]),('perpendicular','opposite','same')))==[2,12,20]
    # Irrational exact projector overlap forces noncommutation and rules out either refinement.
    assert overlap[2][1]==(Fraction(13),Fraction(26,5))
    assert any(sum(x!=(0,0) for x in row)>1 for row in overlap)
    assert any(sum(x!=(0,0) for x in col)>1 for col in zip(*overlap))
    out={'schema':'rime.exploratory.endogenous-incidence-exact.v1','claim_status':'Computational Certificate','certificate_kind':'exact_finite_algebraic','source_repo_data_sha256':digest,'family_generator_indices':family,'sector_roots':[str(r) for r in ROOTS],'dimensions':dims,'carrier_core_dimensions':carrier_dims,'counts':dict(stats),'face_pair_counts_including_inverse_choices':bypair,'triple_counts':{','.join(map(str,k)):dict(v) for k,v in sorted(bytriple.items())},'canonical_overlap_Qsqrt5':[[[str(y) for y in x] for x in row] for row in overlap], 'rank_signatures':[list(k)+[v] for k,v in sorted(signatures.items())], 'face_pair_route_tables_zero_based':route_tables, 'common_supported_triples':sorted(common_support),'survival_by_face_relation':{k:sorted(v) for k,v in survival.items()},'zero_mechanisms_by_face_relation':zero_mechanisms}
    a.out.write_text(json.dumps(out,indent=2)+'\n');print('PASS',a.out)
if __name__=='__main__':main()
