"""Exact finite controls for the distance-layer envelope (Python 3 stdlib).
Finite checks only; the general result uses a positive comparison vector.
"""
from itertools import product, combinations
from collections import deque
from fractions import Fraction as F
import argparse, json, random

def gauss_mean(rows,k):
    n=len(rows)
    a=[[F(i==j)-F(rows[i].count(j),k) for j in range(n)]+[F(1)] for i in range(n)]
    for j in range(n):
        p=next(i for i in range(j,n) if a[i][j]); a[j],a[p]=a[p],a[j]
        z=a[j][j]; a[j]=[x/z for x in a[j]]
        for i in range(n):
            if i!=j and a[i][j]:
                z=a[i][j]; a[i]=[x-z*y for x,y in zip(a[i],a[j])]
    return [row[-1] for row in a]

def control(letters,steps):
    n,k=len(letters[0]),len(letters)
    pairs=list(combinations(range(n),2)); ix={p:i for i,p in enumerate(pairs)}
    rows=[tuple(-1 if a[x]==a[y] else ix[tuple(sorted((a[x],a[y])))] for a in letters) for x,y in pairs]
    # Reverse BFS from absorbed state.
    rev=[[] for _ in range(len(pairs)+1)]; d=[None]*len(pairs)+[0]
    for i,row in enumerate(rows):
        for j in row: rev[j].append(i)
    q=deque([-1])
    while q:
        j=q.popleft()
        for i in rev[j]:
            if d[i] is None: d[i]=d[j]+1; q.append(i)
    if None in d: return None
    D=max(d); m=[sum(k**i for i in range(D-j+1,D+1)) for j in range(D+1)]
    h=gauss_mean(rows,k)
    assert all(h[i]<=m[d[i]] for i in range(len(pairs)))
    tight={i for i,row in enumerate(rows) if sorted(d[j] for j in row)==[d[i]-1]+[D]*(k-1)}
    # Largest transient forward-invariant subset of tight rows.
    good=tight.copy()
    while True:
        nxt={i for i in good if all(j==-1 or j in good for j in rows[i])}
        if nxt==good: break
        good=nxt
    equal=max(h)==m[D]
    assert equal==bool(good)
    assert all((h[i]==m[d[i]])==(i in good) for i in range(len(pairs)))
    assert not good or any(d[i]==D for i in good)
    # Exact survival word counts, indexed by remaining distance.
    counts=[1]*len(pairs)+[0]; run=[0]+[1]*D
    for _ in range(steps):
        counts=[sum(counts[j] for j in row) for row in rows]+[0]
        run=[0]+[run[j-1]+(k-1)*run[D] for j in range(1,D+1)]
        assert all(counts[i]<=run[d[i]] for i in range(len(pairs)))
        assert all(counts[i]==run[d[i]] for i in good)
    # Global subset chain, and shortest reset length.
    full=frozenset(range(n)); states=[full]; idx={full:0}; dep=[0]; grow=[]; r=None
    for i,s in enumerate(states):
        row=[]
        for a in letters:
            t=frozenset(a[x] for x in s)
            if len(t)==1:
                row.append(-1)
                if r is None:r=dep[i]+1
            else:
                if t not in idx: idx[t]=len(states); states.append(t); dep.append(dep[i]+1)
                row.append(idx[t])
        grow.append(tuple(row))
    hg=gauss_mean(grow,k)[0]; bound=sum(k**j for j in range(1,r+1))
    assert (hg==bound)==(max(h)==bound)
    assert max(h)<=hg<=(n-1)*m[D]
    # Survival counts of the global chain bounded by run(r), no independence assumed.
    cg=[1]*len(states)+[0]; rr=[0]+[1]*r
    for _ in range(steps):
        cg=[sum(cg[j] for j in row) for row in grow]+[0]
        rr=[0]+[rr[j-1]+(k-1)*rr[r] for j in range(1,r+1)]
        assert cg[0]<=rr[r]
    return dict(D=D,r=r,H=str(max(h)),global_mean=str(hg),distance_equal=equal,reset_equal=max(h)==bound,strict_D=D<r)

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--steps',type=int,default=40);ap.add_argument('--sample4',type=int,default=500);a=ap.parse_args()
    rng=random.Random(26); reports=[]
    for n,k,mode in [(2,2,'all'),(3,2,'all'),(2,3,'all'),(4,2,'sample')]:
        inputs=product(range(n),repeat=n*k) if mode=='all' else (tuple(rng.randrange(n) for _ in range(n*k)) for _ in range(a.sample4))
        stats=dict(n=n,k=k,mode=mode,automata=0,synchronizing=0,distance_equal=0,reset_equal=0,strict_D=0)
        for x in inputs:
            stats['automata']+=1
            result=control([x[j*n:(j+1)*n] for j in range(k)],a.steps)
            if result is not None:
                stats['synchronizing']+=1
                for f in ('distance_equal','reset_equal','strict_D'):stats[f]+=result[f]
        reports.append(stats)
    c3=control([(1,2,0),(0,1,0)],a.steps)
    family=[]
    for k in (2,3,4):
        for r in range(1,7):
            z=control([tuple(min(i+1,r) for i in range(r+1))]+[tuple(0 if i<r else r for i in range(r+1))]*(k-1),a.steps)
            assert z['D']==z['r']==r and z['distance_equal'] and z['reset_equal'];family.append(z)
    print(json.dumps(dict(arithmetic='exact integers and fractions',steps=a.steps,enumeration=reports,cerny3=c3,rare_run_cases=len(family),status='PASS'),indent=2))
if __name__=='__main__':main()
