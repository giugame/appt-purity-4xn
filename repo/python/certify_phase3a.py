"""Step 3A proof certificate. Run with Python 3.10+ without -O. No dependencies."""
import json
from fractions import Fraction
from itertools import combinations
from math import gcd
from pathlib import Path

from phase3a import cut, evaluate, study, target, vertices, winner

TESTS = [(1,1,0,0), (1,1,1,1), (9,9,2,0), (11,9,6,1)]


def determinant(matrix):
    """Bareiss determinant, including the empty minor."""
    a=[row[:] for row in matrix]
    if not a:
        return 1
    sign=previous=1
    for k in range(len(a)-1):
        i=next((i for i in range(k,len(a)) if a[i][k]),None)
        if i is None:
            return 0
        if i!=k:
            a[i],a[k]=a[k],a[i]
            sign=-sign
        pivot=a[k][k]
        for i in range(k+1,len(a)):
            for j in range(k+1,len(a)):
                value=pivot*a[i][j]-a[i][k]*a[k][j]
                assert value%previous==0
                a[i][j]=value//previous
        previous=pivot
    return sign*a[-1][-1]


def minors_enumeration(rows):
    """Independent enumeration using supports and signed maximal minors."""
    size=len(rows[0])
    rays=set()
    for k in range(1,len(rows)+2):
        for support in combinations(range(size),k):
            sub=[[row[j] for j in support] for row in rows]
            for active in combinations(sub,k-1):
                z=[(-1)**j*determinant([row[:j]+row[j+1:] for row in active])
                   for j in range(k)]
                if max(z)<0:
                    z=[-a for a in z]
                if min(z)<=0 or any(sum(a*b for a,b in zip(z,row))<0 for row in sub):
                    continue
                ray=[0]*size
                factor=gcd(*z)
                for j,b in zip(support,z):
                    ray[j]=b//factor
                rays.add(tuple(ray))
    return rays


def direct_finite(rays):
    """Independently expand all lifts and sum the actual spectral entries."""
    records=[]
    for n in range(4,28):
        d=4*n
        limit=target(4,n)
        equals=[]
        count=0
        margin=None
        for x in rays:
            extra=d-16
            for a in (range(extra+1) if x[5] else (0,)):
                gaps=x[:5]+(0,)*a+(x[5],)+(0,)*(extra-a)+x[6:]
                spectrum=[0]*d
                total=0
                for k in reversed(range(d)):
                    total+=gaps[k]
                    spectrum[k]=total
                T=sum(spectrum)
                F=Fraction(sum(w*w for w in spectrum),T*T)
                gap=limit-F
                assert gap>=0,(n,x,a,gap)
                if gap==0:
                    equals.append(tuple((k,w) for k,w in enumerate(gaps,1) if w))
                else:
                    margin=gap if margin is None else min(margin,gap)
                count+=1
        expected=winner(4,n)
        assert equals==[expected]
        best,ties,count2=evaluate(4,n,rays)
        assert best==limit and ties==equals and count2==count
        assert count==225+26*extra
        records.append(dict(n=n,vertices=count,F=str(limit),exact_gap="0",
                            unique_ordered=True,gaps=expected,
                            runner_up_deficit=str(margin)))
    return records


def infinite_tail(rays,start):
    """Newton forward-difference sign certificates for both parities."""
    central=tuple(2 if j==5 else 3 if j==15 else 0 for j in range(16))
    assert central in rays
    records=[]
    for x in sorted(rays):
        if x==central:
            continue
        base=[sum(x[i:]) for i in range(16)]
        low=sum(x[6:])
        g=x[5]
        high=low+g
        R=high+low
        T0,E0=sum(base),sum(a*a for a in base)
        def polynomial(n,parity):
            # n may vary symbolically within the given parity expression.
            num,den=(4*(15*n+2),(15*n+1)**2) if parity else (4,15*n)
            T=T0+(4*n-16)*low
            E=E0+(4*n-16)*low**2
            if not g:
                return num*T*T-den*E
            K=R*T-E
            return 4*num*K-den*R*R
        differences=[]
        for n0 in [start,start+1]:
            values=[polynomial(n0+2*j,n0%2) for j in range(5)]
            coeff=[]
            while values:
                coeff.append(values[0])
                values=[b-a for a,b in zip(values,values[1:])]
            # The polynomial has degree at most three. Its Newton expansion
            # at j=0 is sum(coeff[k]*binom(j,k)), positive for each j>=0.
            assert coeff[4]==0 and coeff[0]>0 and min(coeff)>=0,(x,n0,coeff)
            differences.append(coeff[:4])
        records.append(dict(ray=x,even=differences[0],odd=differences[1]))
    return records


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so all certificate checks execute")
    # Explicit worst-product coefficients in descending spectral order:
    # largest six slots followed by the smallest ten, on the 16-slot template.
    expanded=[
        [-1,0,0,0,0,0]+[0]*7+[1]*3,
        [-1]*6+[1]*10,
        [-81,-18,-18,0,0,0]+[0,0,0,0,4,18,18,81,81,81],
        [-99,-66,-54,-11,-9,-6]+[1,6,9,11,36,54,66,81,99,121],
    ]
    rows=[tuple(sum(c[:j]) for j in range(1,17)) for c in expanded]
    assert rows==[cut(v) for v in TESTS]
    rays=vertices(4,TESTS)
    independent=minors_enumeration(rows)
    assert len(rays)==len(independent)==225 and set(rays)==independent
    finite=direct_finite(rays)
    # n>=16 has a separate short parity certificate; n=16,...,27 overlap.
    tail=infinite_tail(rays,16)
    diagnostics={}
    for m,last in [(4,27),(5,45)]:
        v2=(1,1)+(0,)*(m-2)
        vm=(1,)*m
        v3=(1,1,1)+(0,)*(m-3)
        for tests in [[v2,vm],[v2,vm,v3]]:
            diagnostics[f"m{m}_{len(tests)}cuts"]=study(m,tests,range(m,last+1))
    obj=dict(tests=TESTS,cut_matrix=rows,reduced_rays=sorted(rays),
             finite=finite,tail_start=16,tail_certificates=tail,diagnostics=diagnostics)
    Path("phase3a_certificate.json").write_text(json.dumps(obj,indent=1))
    print(f"PASS: {len(rays)} independently enumerated rays, "
          f"{sum(q['vertices'] for q in finite)} lifted vertices, "
          f"{2*len(tail)} strict polynomial certificates.")


if __name__=="__main__":
    main()
