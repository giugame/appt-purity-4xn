"""Exact vertex enumeration in the spectral-gap cone; Python standard library."""
import argparse
import json
from fractions import Fraction
from functools import lru_cache
from itertools import accumulate, combinations
from math import gcd


def cut(v):
    """Half of v^T L v with its worst slot assignment, in gap coordinates."""
    m=len(v)
    head=sorted((a*b for i,a in enumerate(v) for b in v[i+1:]),reverse=True)
    tail=sorted(a*b for i,a in enumerate(v) for b in v[i:])
    return tuple(accumulate([-x for x in head]+tail))


def rank(rows):
    a=[list(row) for row in rows]
    if not a:
        return 0
    k=0
    for j in range(len(a[0])):
        pivot=next((i for i in range(k,len(a)) if a[i][j]),None)
        if pivot is None:
            continue
        a[k],a[pivot]=a[pivot],a[k]
        for i in range(k+1,len(a)):
            if a[i][j]:
                p,q=a[k][j],a[i][j]
                g=gcd(p,q)
                a[i]=[(p//g)*b-(q//g)*c for b,c in zip(a[i],a[k])]
        k+=1
        if k==len(a):
            break
    return k


def vertices(m,tests):
    size=m*m
    rays=[(tuple(int(i==j) for j in range(size)),1<<i,0) for i in range(size)]
    constraints=[]
    for v in tests:
        c=cut(v)
        bit=1<<len(constraints)
        @lru_cache(None)
        def adjacent(support,tight):
            if support.bit_count()>tight.bit_count()+2:
                return False
            indices=[j for j in range(size) if (support>>j)&1]
            rows=[[row[j] for j in indices] for i,row in enumerate(constraints)
                  if (tight>>i)&1]
            return len(indices)-rank(rows)==2
        pos,neg,keep=[],[],[]
        for x,s,t in rays:
            a=sum(k*l for k,l in zip(x,c))
            if a==0:
                keep.append((x,s,t|bit))
            elif a>0:
                pos.append((x,s,t,a))
                keep.append((x,s,t))
            else:
                neg.append((x,s,t,-a))
        for x,s,t,a in pos:
            for y,u,w,b in neg:
                if not adjacent(s|u,t&w):
                    continue
                z=tuple(b*i+a*j for i,j in zip(x,y))
                g=gcd(*z)
                keep.append((tuple(i//g for i in z),s|u,(t&w)|bit))
        constraints.append(c)
        rays=keep
    return [x for x,_,_ in rays]


def target(m,n):
    d=m*n
    N=(m*m-1)*n
    one=Fraction(d+8,(d+2)**2)
    cen=Fraction(m,N) if (m-1)*n%2==0 else Fraction(m*(N+2),(N+1)**2)
    return max(one,cen)


def winner(m,n):
    d=m*n
    if target(m,n)==Fraction(d+8,(d+2)**2):
        return ((1,2),(d,1))
    h=((m-1)*n+1)//2
    g=gcd(2,m-1)
    return ((h,2//g),(d,(m-1)//g))


def evaluate(m,n,rays):
    d=m*n
    r=m*(m-1)//2
    extra=d-m*m
    best=Fraction(0)
    ties=[]
    count=0
    for x in rays:
        gaps=[(j+1+(extra if j+1>r else 0),a) for j,a in enumerate(x) if a]
        # Every extreme ray has at most one occupied middle coordinate.
        # Moving that coordinate changes trace and squared norm affinely.
        pos=next((i for i,(j,a) in enumerate(gaps) if j==r),None)
        mass=sum(j*a for j,a in gaps)
        energy=sum(min(j,k)*a*b for j,a in gaps for k,b in gaps)
        ds=de=0
        if pos is not None:
            ds=gaps[pos][1]
            de=ds*(ds+2*sum(a for j,a in gaps[pos+1:]))
        for shift in range(extra+1 if ds else 1):
            count+=1
            e=energy+shift*de
            den=(mass+shift*ds)**2
            cmp=e*best.denominator-den*best.numerator
            if cmp>=0:
                if cmp>0:
                    best=Fraction(e,den)
                    ties=[]
                lifted=list(gaps)
                if ds:
                    lifted[pos]=(r+shift,ds)
                ties.append(tuple(lifted))
    return best,ties,count


def study(m,tests,ns):
    rays=vertices(m,tests)
    result=[]
    for n in ns:
        score,ties,count=evaluate(m,n,rays)
        result.append(dict(m=m,n=n,gap=str(score-target(m,n)),F=str(score),
                           ties=ties,vertices=count,unique=(ties==[winner(m,n)])))
    return result


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("m",type=int)
    ap.add_argument("vectors",nargs="+",help="comma-separated vector entries")
    ap.add_argument("--last",type=int,default=None)
    args=ap.parse_args()
    m=args.m
    tests=[tuple(map(int,s.split(","))) for s in args.vectors]
    if not all(len(v)==m for v in tests):
        ap.error("vector length differs from local dimension")
    print(json.dumps(study(m,tests,range(m,(args.last or 2*m*m-5)+1))))
