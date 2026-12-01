"""Exact linked support-minor and double-description certificates for m=5."""
import json
import argparse
from fractions import Fraction
from pathlib import Path
from certify_phase3a import minors_enumeration
from phase3a import cut, evaluate, vertices


def verify():
    tests=[(1,1,0,0,0),(1,1,1,0,0),(1,1,1,1,1)]
    rays=vertices(5,tests)
    assert len(rays)==750 and set(rays)==minors_enumeration(list(map(cut,tests)))
    finite=[]
    for n in range(25,41):
        F,ties,k=evaluate(5,n,rays)
        expected={((2*n,1),(5*n,2))}
        if n==25:
            expected.add(((1,5),(40,1),(125,3)))
        assert F==Fraction(5,24*n) and set(ties)==expected and len(ties)==len(expected)
        finite.append(dict(n=n,F=str(F),vertices=k,ties=ties))
    # For the extraneous 9,4^[39],3^[85] vertex, v^T L v <0 already
    # at v=(6,6,1,0,0), in the original ordering with top pair 12.
    matrix=[[6 if i==j else -6 if {i,j}=={0,1} else -1 for j in range(5)]
            for i in range(5)]
    v=[6,6,1,0,0]
    exclusion=sum(v[i]*matrix[i][j]*v[j] for i in range(5) for j in range(5))
    assert exclusion==-18
    central=tuple(1 if j==9 else 2 if j==24 else 0 for j in range(25))
    assert central in rays
    infinite=[]
    for x in sorted(set(rays)-{central}):
        base=[sum(x[i:]) for i in range(25)]
        g,lo=x[9],sum(x[10:])
        R=2*lo+g
        def polynomial(n):
            T=sum(base)+(5*n-25)*lo
            E=sum(a*a for a in base)+(5*n-25)*lo**2
            return 20*(R*T-E)-24*n*R**2 if g else 5*T*T-24*n*E
        vals=[polynomial(26+j) for j in range(4)]
        coeff=[]
        while vals:
            coeff.append(vals[0])
            vals=[b-a for a,b in zip(vals,vals[1:])]
        assert coeff[0]>0 and min(coeff)>=0 and coeff[3]==0
        infinite.append([x,coeff[:3]])
    # The central lift (3^[h],2^[5n-h]) has trace 10n+h, energy 20n+5h;
    # 5*(10n+h)^2-24n*(20n+5h)=5*(h-2n)^2.
    return dict(tests=tests,finite=finite,negative_quadratic_form=exclusion,
                infinite_start=26,noncentral=infinite)


if __name__=='__main__':
    if not __debug__: raise RuntimeError('Run without -O')
    obj=verify()
    parser=argparse.ArgumentParser()
    parser.add_argument('--out',type=Path,default=Path(__file__).resolve().parents[1]/'data/theorem2.json')
    parser.parse_args().out.write_text(json.dumps(obj))
    print('PASS m=5: n=25 PSD exclusion; 749 strict polynomial certificates for every n>=26.')
