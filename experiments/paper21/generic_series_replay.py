#!/usr/bin/env python3
"""Exact Paper XXI generic itinerary count replay (stdlib only).

Three independent paths: algebraic formal-series coefficients, walk DP
on P^1(Q), and direct enumeration of integral prefix poles.
"""
from collections import defaultdict
from math import gcd
from pathlib import Path
import argparse
import json

def normalize(a,b):
    g=gcd(a,b)
    if not g:
        raise ValueError("the zero vector does not represent a projective point")
    a,b=a//g,b//g
    return (-a,-b) if b<0 or (b==0 and a<0) else (a,b)

def moves(x):
    a,b=x
    return (normalize(-b,a),normalize(-b,a+b),normalize(-a-b,a))

def walk_dp(n):
    root=(1,0)
    f={root:1}
    alive={root:1}
    ret=[1]; avoid=[1]
    for _ in range(n):
        nf=defaultdict(int); na=defaultdict(int)
        for x,c in f.items():
            for y in moves(x): nf[y]+=c
        for x,c in alive.items():
            for y in moves(x):
                if y!=root: na[y]+=c
        f,alive=nf,na
        ret.append(f.get(root,0))
        avoid.append(sum(alive.values()))
    return ret,avoid

def algebraic_series(n):
    h=[0]*(n+1); h[0]=1
    for k in range(2,n+1):
        h[k]=h[k-1]+h[k-2]+sum(h[i]*h[k-2-i] for i in range(k-1))
    # R = (1-z^2 H-z^2)/((1-4z^2)(1-z^2 H)-2z^2(1+2z))
    def get(a,i): return a[i] if 0<=i<len(a) else 0
    num=[int(k==0)-get(h,k-2)-int(k==2) for k in range(n+1)]
    den=[int(k==0)-6*int(k==2)-4*int(k==3)-get(h,k-2)+4*get(h,k-4)
         for k in range(n+1)]
    r=[]; a=[]
    for k in range(n+1):
        r.append(num[k]-sum(den[i]*r[k-i] for i in range(1,k+1)))
        a.append(3**k-sum(r[i]*a[k-i] for i in range(1,k+1)))
    return h,r,a

def brute(n):
    # Prefix G = [[a,b],[c,d]]; each new pole is [d:-c].
    counts=[0]*(n+1); determinants=[set() for _ in range(n+1)]
    def visit(k,m,poles,absdet):
        counts[k]+=len(set(poles))+1
        determinants[k].update(absdet)
        if k==n: return
        a,b,c,d=m
        for m1 in [(-c,-d,a,b),(-c,-d,a+c,b+d),(-a-c,-b-d,a,b)]:
            _,_,c1,d1=m1
            v=normalize(d1,-c1)
            ds={abs(x*v[1]-y*v[0]) for x,y in poles}
            visit(k+1,m1,poles+[v],absdet | (ds-{0}))
    visit(0,(1,0,0,1),[(1,0)],set())
    return counts,determinants

def prime_factors(n):
    ans=set()
    k=2
    while k*k<=n:
        while n%k==0: ans.add(k); n//=k
        k+=1
    if n>1: ans.add(n)
    return ans

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--depth',type=int,default=16)
    ap.add_argument('--brute-depth',type=int,default=10)
    ap.add_argument('--out',type=Path)
    args=ap.parse_args()
    if not 0 <= args.brute_depth <= args.depth:
        ap.error("require 0 <= brute-depth <= depth")
    if args.out:
        args.out = args.out.resolve()
        results = (Path(__file__).resolve().parent / "results").resolve()
        if args.out.is_relative_to(results):
            ap.error("write replay output outside the retained results directory")
    h,r,a=algebraic_series(args.depth)
    if (r, a) != walk_dp(args.depth):
        raise ValueError("algebraic series and rational-projective walk DP disagree")
    b,ds=brute(args.brute_depth)
    fib=[0,1]
    for k in range(args.depth+2): fib.append(fib[-1]+fib[-2])
    rows=[]
    for d in range(args.depth+1):
        B=3**d*fib[d+3]
        N=3**d+sum(3**(d-k)*a[k] for k in range(d+1))
        if d <= args.brute_depth and N != b[d]:
            raise ValueError(f"prefix-pole enumeration disagrees at depth {d}")
        rows.append(dict(depth=d,returns=r[d],avoid=a[d],B=B,N=N,Z=B-N))
    print("PASS algebraic series = exact rational-projective walk DP")
    print("PASS direct prefix-pole enumeration through depth",args.brute_depth)
    print("d,return,avoid,B,N,Z")
    for x in rows: print(','.join(str(v) for v in x.values()))
    print("determinant spectrum (direct enumeration):")
    for d,D in enumerate(ds):
        E=set().union(*(prime_factors(k) for k in D))
        print(d,sorted(D),sorted(E))
    if args.out:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(json.dumps(dict(rows=rows,det_spectrum=[sorted(x) for x in ds],
            excluded_primes=[sorted(set().union(*(prime_factors(k) for k in D))) for D in ds],
            verification=dict(walk_depth=args.depth,brute_depth=args.brute_depth)),indent=2)+'\n',
            encoding="utf-8", newline="\n")
if __name__=='__main__': main()
