"""Integer Bernstein proof, with an independent unbounded-n polynomial tail."""
from fractions import Fraction
from math import comb
import json
import argparse
from pathlib import Path


def square(w):
    a,b,c=w
    return [a*a,2*a*b,b*b+2*a*c,2*b*c,c*c]


def central(m,n):
    N=(m*m-1)*n
    return (m*(N+2),(N+1)**2) if (m-1)*n%2 else (m,N)


def difference(m,n,h,P):
    # a*S^2-b*sum w_i^2, ascending powers of u=t-1 after rescaling by 2t
    W=(m+1,3*m+3,6),(m+1,m+3,2),(m-1,m+1,2)
    def weighted(q):
        A,B,C=q
        return A+(h-1)*B+(m*n-h)*C
    T=list(map(weighted,zip(*W)))
    E=list(map(weighted,zip(*map(square,W))))
    return [P[0]*x-P[1]*y for x,y in zip(square(T),E)]


def bernstein(row,depth=0):
    if min(row)>=0: return depth
    assert depth<8 and max(row)>=0
    left,right=[],[]
    while row:
        left.append(row[0]<<(len(row)-1))
        right.append(row[-1]<<(len(row)-1))
        row=[a+b for a,b in zip(row,row[1:])]
    return max(bernstein(left,depth+1),bernstein(right[::-1],depth+1))


def tail_signs(m,n):
    # For each u coefficient q_i(h), extract its quadratic coefficients.
    P=central(m,n)
    h0=((m-1)*n+1)//2
    D=lambda h:difference(m,n,h,P)
    signs=[]
    for i,(left,constant,right) in enumerate(zip(D(-1),D(0),D(1))):
        a=(left+right)//2-constant
        b=(right-left)//2
        assert (left+right)%2==0 and (right-left)%2==0
        if i==0:
            # In y=h-h0, q0=a*y^2+b0*y. Since |y|<=y^2 for integers,
            # a>=|b0| suffices. h0 is affine on either parity.
            b0=2*a*h0+b
            signs.extend((a-b0,a+b0))
            identities=[D(h0)[0]]
        elif i in (1,2):
            signs.extend((a,4*a*constant-b*b))
        else:
            identities.append(a)
            signs.extend((constant,D(m*n)[i]))
    return signs,identities


def certify(m):
    end=2*m*m-4
    dmax=cases=0
    for n in range(m,end):
        d=m*n
        p=max(Fraction(d+8,(d+2)**2),Fraction(*central(m,n)))
        for h in range(m*(m-1)//2,d-m*(m+1)//2+1):
            D=difference(m,n,h,(p.numerator,p.denominator))
            dmax=max(dmax,bernstein([x*(12//comb(4,i)) for i,x in enumerate(D)]))
            cases+=1
    tails=[]
    for n0 in (end,end+1):
        # On fixed parity, Pnum has degree <=1, Pden <=2. D(h) at affine
        # h has degree <=3. Products in the discriminants have degree <=6.
        vals=[tail_signs(m,n0+2*j) for j in range(8)]
        assert all(not any(ids) for _,ids in vals)  # Eight roots certify identity.
        results=[]
        for k,samples in enumerate(zip(*(s for s,_ in vals))):
            row=list(samples)
            newton=[]
            while row:
                newton.append(row[0])
                row=[b-a for a,b in zip(row,row[1:])]
            assert newton[-1]==0 and min(newton)>=0
            if k in (2,4): assert newton[0]>0   # positive leading h^2 coefficient
            results.append(newton[:-1])
        tails.append(dict(n0=n0,forward_differences=results))
    return dict(m=m,finite_cases=cases,subdivision_depth=dmax,tails=tails)


if __name__=='__main__':
    if not __debug__: raise RuntimeError('Run without -O')
    results=[certify(m) for m in range(4,10)]
    assert sum(o['finite_cases'] for o in results)==195810
    qutrit=certify(3)
    assert qutrit['finite_cases']==176
    # Tran's witness at m=10, t=7/2, h=160, n=38. Weights are 14 times
    # (3C-(m-2)/t, C+1, C) with C=(m+2t-3)/2.
    m,n,h,t=10,38,160,Fraction(7,2)
    C=(m+2*t-3)/2
    A,B,C=(14*(3*C-(m-2)/t),14*(C+1),14*C)
    delta=B-C
    chi=2*C-(m-3)*delta
    assert m*(m-1)//2<=h<=m*n-m*(m+1)//2 and chi>0 and (3*C-A)*chi==2*(m-2)*delta**2
    S=A+(h-1)*B+(m*n-h)*C
    excess=(A*A+(h-1)*B*B+(m*n-h)*C*C)/S**2-max(Fraction(388,382**2),Fraction(*central(m,n)))
    assert excess==Fraction(165316,2864737832445)
    parser=argparse.ArgumentParser()
    parser.add_argument('--out',type=Path,default=Path(__file__).resolve().parents[1]/'data/theorem3.json')
    parser.parse_args().out.write_text(json.dumps(
        dict(exclusions=results,qutrit=qutrit,m10_excess=str(excess)),indent=1))
    print('PASS Bernstein: 195810 triples and 12 infinite progressions at m=4..9; '
          'qutrit base case; positive m=10 control.')
