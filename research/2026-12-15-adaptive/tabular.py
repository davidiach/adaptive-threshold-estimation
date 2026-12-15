"""Exact checks for tabulated adaptive calls."""
from fractions import Fraction as Q
from math import comb, lcm
from pathlib import Path

import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "2026-12-15-universal"))
try:
    from aged import check, positive, square
    from cubic import homogeneous
finally:
    sys.path.pop(0)

F = BETA = 10**8
UNIT = 10**10
RHO = Q(505,1000)


def tables():
    """Read (N, lo, hi, beta) headers and (depth, |balance|, stop mass, A, B) entries."""
    with Path(__file__).with_name('scores.txt').open() as f:
        rows=[]
        for line in f:
            values=list(map(int,line.split()))
            if len(values)==4:
                rows.append((*values,{}))
            else:
                j,s,p,x,y=values
                cuts=rows[-1][-1]
                check((j,s) not in cuts, "duplicate entry",j,s)
                cuts[j,s]=p,x,y
    return rows


def prepare(table):
    """Map each signed state to its arrival mass, stopped mass and signed scores."""
    N,lo,hi,beta,cuts=table
    check(N>=1 and hi>lo>3*N and beta>0, "table parameters")
    prev=[UNIT]
    rows={}
    for j in range(1,N+1):
        nxt=[]
        for i in range(j+1):
            s=2*i-j
            mass=(prev[i-1] if i else 0)+(prev[i] if i<j else 0)
            stop,x,y=cuts.get((j,abs(s)),(0,0,0))
            check(0<=stop<=mass and (s or x==y==0), "payment",j,s)
            nxt.append(mass-stop)
            if stop:
                sign=-1 if s<0 else 1
                rows[j,s]=mass,stop,sign*x,sign*y
        prev=nxt
    check(not any(prev), "cap")
    check(set(cuts)=={(j,abs(s)) for j,s in rows}, "unreachable or invalid entries")
    return rows


def verify(table):
    """Check both risk inequalities over the full gap interval at both endpoints."""
    N,lo,hi,beta,cuts=table
    rows=prepare(table)
    D=1+Q(N,lo-2*N)
    R=Q(N,lo-3*N)
    B=Q(beta,BETA)
    mass=UNIT*2**N
    for end,P in enumerate([lo,hi]):
        T,H,V,W=([0]*(N+1) for i in range(4))
        for (j,s),(_,count,x,y) in rows.items():
            z=(x,y)[end]
            i=(s+j)//2
            for r in range(N-j+1):
                a=count*comb(N-j,r)
                T[i+r]+=j*a
                H[i+r]+=z*a
                V[i+r]+=z*z*a
                W[i+r]+=j*z*z*a
        # Bias 1/2 - EZ and the AM-GM bound w, scaled to integers.
        factors=[Q(1,2),-Q(1,F),B/2,D/(2*B*F**2),R/(2*B*F**2*N)]
        scale=lcm(*(q.denominator for q in factors))
        half,h,t,v,w=[int(scale*q) for q in factors]
        bias=homogeneous([h*x for x in H])
        bias[0]+=mass*half
        sd=homogeneous([t*a+v*b+w*c for a,b,c in zip(T,V,W)])
        loss=[P*x+y for x,y in zip(square(bias),square(sd))]
        for shift,rhs in [(0,RHO**2),(2,RHO**2*16*(lo+hi-P)/(lo+hi)**2)]:
            bound=rhs*P*(scale*mass)**2
            poly=[0]*shift+[-bound.denominator*x for x in loss]
            poly[0]+=bound.numerator
            positive(poly,len(poly)-1)


def estimate(m, flip, *, randrange):
    """Use exactly m flips with a fresh label per call and independent draws."""
    if type(m) is not int or not 39<=m<2048:
        raise ValueError("integer budget in [39,2048) required")
    P=m+1
    table=next(t for t in tables() if t[1]<=P<=t[2])
    N,lo,hi,beta,cuts=table
    rows=prepare(table)
    total=count=j=s=0
    for _ in range(m):
        x=flip(count)
        if type(x) is not int or x not in (-1,1):
            raise ValueError("each flip must return -1 or +1")
        s+=x
        j+=1
        if (j,s) in rows:
            mass,stop,a,b=rows[j,s]
            if randrange(mass)<stop:
                total+=(hi-P)*a+(P-lo)*b
                count+=1
                j=s=0
    return min(Q(1),max(Q(0),Q(1,2)+Q(total,(hi-lo)*count*F)))


def policy_checks():
    from random import Random

    for table in tables():
        N,lo,hi,_,_=table
        rows=prepare(table)
        for P in (lo,(lo+hi)//2,hi):
            for seed in range(2):
                rng=Random(P+seed)
                tape=rng.choices([-1,1],k=P-1)
                # Independent replay on a fixed flip tape with saved uniform draws.
                expected=Q(0)
                count=j=s=0
                labels=[]
                draws=[]
                for x in tape:
                    labels.append(count)
                    j+=1
                    s+=x
                    if (j,s) in rows:
                        mass,stop,a,b=rows[j,s]
                        r=rng.randrange(mass)
                        draws.append((mass,r))
                        if r<stop:
                            expected+=Q(a,F)+Q((P-lo)*(b-a),F*(hi-lo))
                            count+=1
                            j=s=0
                    check(j<N,"cap exceeded",P)
                target=min(Q(1),max(Q(0),Q(1,2)+expected/count))
                for sign in (-1,1):
                    outcomes=iter(zip(labels,tape))
                    coins=iter(draws)
                    def flip(i):
                        label,x=next(outcomes)
                        check(label==i,"coin label",P)
                        return sign*x
                    def uniform(n):
                        mass,r=next(coins)
                        check(n==mass,"uniform range",P)
                        return r
                    y=estimate(P-1,flip,randrange=uniform)
                    check(next(outcomes,None) is None and next(coins,None) is None,
                          "unused draws",P)
                    check(y==(target if sign==1 else 1-target),"value",P)


if __name__=="__main__":
    expected=40
    for table in tables():
        check(table[1]==expected,"coverage",expected)
        verify(table)
        expected=table[2]+1
    check(expected==2049,"last endpoint",expected)
    policy_checks()
    print("All adaptive call tables verified.")
