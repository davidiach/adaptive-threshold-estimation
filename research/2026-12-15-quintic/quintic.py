"""Proof by integer arithmetic for a quintic score and a sharpened risk bound."""
from collections import defaultdict
from fractions import Fraction as Q
from math import comb, factorial, isqrt, lcm

from pathlib import Path
import sys

RESEARCH = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(RESEARCH / "2026-12-15-universal"), str(RESEARCH / "2026-12-15-adaptive")]
try:
    from cubic import blocks, falls, survival, scalar_checks as wallis_checks
    from aged import check, transform, square
    from tilted import integrate, stopping
finally:
    del sys.path[:2]


K,MIN=25,82
L=Q(1,4)
KVAL = (K-Q(25,164),K+Q(25,164))
RHO=Q(505,1000)
D,R=Q(10172,10000),Q(43,1000)
BETA,ETA=Q(39207012,10**8),Q(983552,10**8)
M,J,U=165,70,Q(4)
BASE=(155393065,-42880719,98197438,13162656,-162874687,56727628,-1859719,-1966766,
      6269310,-1217836,5823392,-953644,365051,-89727,-4448,1769)
FIRST=(156467908,-43835132,97405672,13741293,-166915065,59492570,-2103086,-2091182,
       6361667,-1366461,5780848,-843367,-301298,327848,-41563,-16439)


def parameters(k,t):
    coeff=[(a+MIN*t*(b-a))/10**8 for a,b in zip(BASE,FIRST)]
    return [a+(k-K)*b for a,b in zip(coeff[:8],coeff[8:])]


def scores(k,t):
    a,b,h,g,e,r,p,q=parameters(k,t)
    natural=[(1,0,Q(1)),(1,1,a),(3,0,b),(1,2,e),(3,1,r),(5,0,p)]
    cap=[(1,0,h),(3,0,g),(5,0,q)]
    return natural,cap


def components(k,t):
    means=defaultdict(Q)
    variance=defaultdict(Q)
    work=defaultdict(Q)
    def natural(out,r,q,c):
        for dr,dq,t in [(0,0,1),(2,0,L),(0,1,-3*L)]:
            out[r+dr,q+dq,False]+=c*t
            out[r+dr,0,True]-=c*t
    def survive(out,r,q,c):
        out[r,0,True]+=c*(1+L)
        out[r+2,0,True]+=c*L
    natural(work,0,1,BETA/2)
    survive(work,0,1,BETA/2)
    for terms,add in zip(scores(k,t),(natural,survive)):
        for r,q,c in terms:
            add(means,r,q,-c/4)
            for i,j,z in terms:
                add(variance,r+i,q+j,c*z*D/(32*BETA))
                add(variance,r+i,q+j+1,c*z*R/(32*BETA))
    return means,work,variance


def rectangle(poly):
    m,n=map(max,zip(*poly))
    return max(sum(c*Q(comb(i,r)*comb(j,s),comb(m,r)*comb(n,s)*4**r)/U**(2*s)
                   for (r,s),c in poly.items() if r<=i and s<=j)
               for i in range(m+1) for j in range(n+1))


def root(x):
    return Q(isqrt(int(10**18*x))+1,10**9)


def tail():
    rate=Q(11,12)-Q(11,M)
    check(15*Q(5642,10000)**2<Q(11,5)**2,"tail decay")
    denom=int(sum((rate*U*U)**j/factorial(j) for j in range(60)))
    eta=U*Q(11,5*denom)
    def bound(r):
        return eta*sum(co*U**b/Q(M)**((r+b)//2-j) for (j,b),co in survival(r).items())
    for k in KVAL:
        for t in (Q(0),Q(1,M)):
            score,capscore=scores(k,t)
            tilt=[(0,0,1),(2,0,L),(0,1,-3*L)]
            mean=integrate(score,tilt)
            check(mean.pop((0,0))==2,"leading mean")
            A={(r,j-1):v/4 for (r,j),v in mean.items() if v}
            check(min(j for r,j in A)>=0,"bias powers")
            A2=defaultdict(Q)
            for (r,j),v in A.items():
                for (p,q),w in A.items():
                    A2[r+p,j+q+1]+=v*w
            lims=[]
            for extra in [0,1]:
                pos=tilt+[(0,2,(3*L/2)**2)]
                lims.append(rectangle(integrate(score,score,pos,[(0,extra,1)])))
            tail2=rectangle(integrate(score,score,tilt,tilt))
            cap=sum(c*abs(d*e)*bound(i+j+r) for i,c in [(0,1+L),(2,L)]
                    for j,_,d in capscore for r,_,e in capscore)
            mass=(1+L)*bound(0)+L*bound(2)
            f=root(rectangle(A2))+(root(tail2*eta)+root(cap*mass))/4
            work=1+3*L/(2*U**2)
            x=(BETA*work+(D*(lims[0]+cap)+R*(lims[1]+cap))/(16*BETA))/2
            rho=K**2/(2*K-k)*((f+ETA*x)**2/(1-k*ETA**2)+x*x/k)
            check(rho<RHO**2,"tail",k,t)
    print("Uncapped tails verified.",flush=True)


S = J+12
DEG = 2*J+22
EPS = Q(1,10**6)


def error_bound():
    check(U**2/Q(J-5)*(1+Q(1,J-6))**12<1 and 2*J+25<=M,"truncation")
    for k in KVAL:
        errs=[]
        for left,right in zip(components(k,Q(0)),components(k,Q(1,M))):
            err=Q(0)
            for key in left:
                # Middle Bernstein coefficient recovered from the midpoint.
                idx=len(errs)
                half=components(k,Q(1,2*M))[idx][key]
                v=max(abs(left[key]),abs(right[key]),abs(2*half-(left[key]+right[key])/2))
                for l,i,b,a,e,c in blocks(*key):
                    check(l+i<=12 and b<=12 and e>=0,"order")
                    j=(2*J-b)//2+1
                    coeff=1 if a is None else Q(2*falls(l,i,2*j+l)[a],2*j+2*a+1)
                    err+=v*c*coeff*U**(2*j+b)*2/(factorial(j)*Q(M)**e)
                    check(j-1+l<=S and j-1+S+(a+1 if a is not None else l)+e+2<=DEG,
                          "degree bound",key)
            errs.append(err)
        check(sum(errs)<=EPS,"remainder",errs)


def moments(start=M,end=M+DEG,order=2*J):
    """Forward recurrence in x=2d, scaled by 4^n, retaining powers through order."""
    keys=set().union(*(row for row in components(KVAL[0],Q(0))))
    stop={key:[0]*(order+1) for key in keys if not key[2]}
    W=[[int(j==0 and i==0) for i in range(order+1)] for j in range(13)]
    older=[0]*(order+1)
    for n in range(1,end+1):
        def step(r,custom):
            out=[0]*(order+1)
            for j in range(r if custom else r+1):
                k=comb(r-(1 if custom else 0),j)
                vals=W[j] if (r-j)%2==0 else [0]+W[j][:-1]
                out=[v+k*w for v,w in zip(out,vals)]
            return out
        for r in range(13):
            nxt=step(r,False)
            for rr,q,z in stop:
                if rr==r:
                    stop[rr,q,z]=[4*(v+w*n**q-x*(n-1)**q)
                                   for v,w,x in zip(stop[rr,q,z],nxt,W[r])]
        nextG=[((4*n-2)*v-4*(n-1)*w)//n for v,w in zip(W[0],[0,0]+older)]
        nextW=[nextG]+[[2*n*v for v in step(r,True)] for r in range(1,13)]
        older=W[0]
        W=nextW
        if n>=start:
            yield n,{**stop,**{(r,0,True):v for r,v in enumerate(W)}}


def combine(raw,k,n):
    rows=[]
    for idx,terms in enumerate(components(k,Q(1,n))):
        weights=[(c/Q(n)**((r-1)//2+q if idx==0 else r//2-1+q),raw[r,q,z]) for (r,q,z),c in terms.items()]
        scale=lcm(*(q.denominator for q,row in weights))
        out=[0]*len(weights[0][1])
        for weight,row in weights:
            f=int(weight*scale)
            out=[x+y*f for x,y in zip(out,row)]
        rows.append((scale,out))
    return rows


def interpolate(values):
    """Integer coefficients of m! times the polynomial at arguments 0..m."""
    d=len(values)-1
    row=list(values)
    h=[]
    f=factorial(d)
    for i in range(d+1):
        h.append(row[0]*f)
        f//=i+1
        row=[b-a for a,b in zip(row,row[1:])]
    out=[h[-1]]
    for i in reversed(range(d)):
        out=[y-i*x for x,y in zip(out+[0],[0]+out)]
        out[0]+=h[i]
    return out


def chart():
    raw={k:[] for k in KVAL}
    den=[1]
    for i in range(DEG):
        a,b=(2*M-2*i-1,2) if i<S else (M,1)
        den=[a*x+b*y for x,y in zip(den+[0],[0]+den)]
    for n,terms in moments():
        mult=Q(sum(x*(n-M)**i for i,x in enumerate(den)),comb(2*n,n))
        for k in KVAL:
            vals=[]
            for idx,(scale,row) in enumerate(combine(terms,k,n)):
                v=[mult*a*(2*U)**i/(scale*n**((i+1)//2+int(idx>0))) if a else Q(0)
                   for i,a in enumerate(row)]
                check(all(not x or i%2==int(idx==0) for i,x in enumerate(v)),"parity")
                vals.append(v)
            raw[k].append(vals)
    print("Central samples computed.",flush=True)
    for k in KVAL:
        common=lcm(*(x.denominator for batch in raw[k] for row in batch for x in row))
        rows=[]
        for idx in range(3):
            rows.append([interpolate([int(x*common) for x in terms]) if any(terms) else [0]*(DEG+1)
                         for terms in zip(*(batch[idx] for batch in raw[k]))])
        base=[common*factorial(DEG)*10**9*(M*x+y) for x,y in zip(den+[0],[0]+den)]
        for H,tau in [(564189,126),(564190,124)]:
            for i,denom in enumerate(base):
                vals=[[H*((1000*M-tau)*(v[i] if i<=DEG else 0)+1000*(v[i-1] if i else 0)) for v in poly] for poly in rows]
                yield k,H,i,denom,vals



def split(p):
    n=len(p)-1
    return ([v<<(n-i) for i,v in enumerate(transform(p))],
            [v<<i for i,v in enumerate(reversed(transform(reversed(p))))])


def positive_if(p,gate=None,depth=0):
    if min(p)>=0 or (gate is not None and max(gate)<=0):
        return
    check(depth<12,"subdivision depth",depth)
    a,b=split(p)
    c,d=split(gate) if gate is not None else (None,None)
    positive_if(a,c,depth+1)
    positive_if(b,d,depth+1)


def verify_vectors(k,den,rows,mult):
    # Rounding and Taylor errors in each tested entry are bounded by 2*EPS.
    digits=10**14
    eps=int(2*EPS*digits)
    f,c,v=[[x*digits//den for x in row] for row in rows]
    f[0]+=digits//2
    x=[a+b for a,b in zip(c,v)]
    x[0]+=eps
    y=[a-b for a,b in zip(c,v)]
    e=ETA.denominator
    x2=square(transform([a*e for a in x]))
    h=1-k*ETA**2
    d=(e*digits)**2*k.numerator*h.numerator
    for sign in [1,-1]:
        score=[sign*e*a-ETA.numerator*b for a,b in zip(f,y)]
        score[0]+=eps*e
        gate=transform(score)
        loss=[k.numerator*h.denominator*a+k.denominator*h.numerator*b
              for a,b in zip(square(gate),x2)]
        for shift,weight in [(0,Q(1)),(2,mult)]:
            if shift:
                poly=[0,0]+loss
            else:
                poly=loss
            bound=RHO**2*d/weight
            margin=[bound.numerator*comb(len(poly)-1,j)-bound.denominator*a
                    for j,a in enumerate(poly)]
            try:
                positive_if(margin,gate if sign<0 else None)
            except ArithmeticError as e0:
                raise ArithmeticError(k,sign,shift,e0) from e0


def central():
    for k,h,i,d,rows in chart():
        if i==0:
            print("Checking the cap chart at k =",k,"and Wallis numerator",h,flush=True)
        try:
            verify_vectors(k,d,rows,U**2*K**2/(2*K-k))
        except ArithmeticError as e:
            raise ArithmeticError("central",k,h,i,e) from e
    print("Central rectangle verified.",flush=True)


def finite_pairs():
    for n,raw in moments(MIN,M-1,M-1):
        for k in KVAL:
            yield n,k,combine(raw,k,n)


def finite():
    digits=10**14
    for n,k,values in finite_pairs():
        rows=[]
        for idx,(scale,raw) in enumerate(values):
            check(not any(raw[n+1:]),"finite degree",n)
            denom=scale*4**n
            if idx==0:
                rows.append([x*digits//denom for x in raw[:n+1]])
            else:
                rows.append([(1 if x>=0 else -1)*isqrt((x*digits)**2//(n*denom**2))
                             for x in raw[:n+1]])
        try:
            verify_vectors(k,digits,rows,Q(n,4)*K**2/(2*K-k))
        except ArithmeticError as e:
            raise ArithmeticError("finite",n,k,e) from e
    print("Finite caps verified.",flush=True)


def scalar_checks():
    wallis_checks()
    k=min(KVAL)
    delta=Q(363,1000)+Q(685,1000)**11+Q(1,MIN)
    check(k-1-Q(1,MIN)>=22 and 1+delta/(k-2)<=D,"renewal bound")
    check((2*(1+L)*Q(5642,10000))**2<=MIN*Q(16,100)**2,
          "normalized work")
    check(D/(k-1-Q(16,100))<=R and max(KVAL)*ETA**2<1,"variance weights")
    check(2*(Q(11,12)-Q(11,M))*U**2>13,"tail monotonicity")
    check(EPS*10**14>=4*M,"rounding")
    error_bound()
    print("Renewal, rounding and truncation constants verified.",flush=True)


def estimate(m,flip,*,randrange):
    """Use exactly m flips with independent stop draws and fresh labels per call."""
    if type(m) is not int or m<2048:
        raise ValueError("integer budget of at least 2048 required")
    n=(m+13)//25
    a,b,h,g,e,r,p,q=parameters(Q(m+1,n),Q(1,n))
    total=Q(0)
    count=j=s=0
    for _ in range(m):
        x=flip(count)
        if type(x) is not int or x not in (-1,1):
            raise ValueError("each flip must return -1 or +1")
        s+=x
        j+=1
        num,den=stopping(n,j,s)
        natural=randrange(den)<num
        if natural or j==n:
            t=Q(j,n)
            y=Q(s*s,n)
            score=(1+a*t+b*y+e*t*t+r*t*y+p*y*y if natural else h+g*y+q*y*y)
            total+=Q(s,4)*score
            count+=1
            j=s=0
    return min(Q(1),max(Q(0),Q(1,2)+total/count))


if __name__=="__main__":
    scalar_checks()
    tail()
    finite()
    central()
