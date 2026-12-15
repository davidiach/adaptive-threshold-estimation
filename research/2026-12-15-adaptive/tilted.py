"""Exact certificate for tilted balance walks."""
from collections import defaultdict
from fractions import Fraction as Q
from functools import cache
from math import comb, factorial, isqrt, lcm

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "2026-12-15-universal"))
try:
    from aged import check, positive, square
    from cubic import blocks, falls, homogeneous, lift, survival, uncapped
finally:
    sys.path.pop(0)

M, J = 128, 53
K, U = 26, Q(7, 2)
L = Q(1,4)
RHO, D_MAX, R_MAX = Q(5051,10000), Q(10163,10000), Q(44,1000)
KVAL = [K-Q(13,79),K+Q(13,79)]


def parameters(k):
    return tuple((a+(k-K)*b)/10**8 for a,b in zip(
        (74891940,-19333883,129515603,-4927198,29870467),
        (7137341,-1381443,6004157,-1339177,0)))


def components(a,b,h,g,beta):
    means=defaultdict(Q)
    sd=defaultdict(Q)
    def natural(out,r,q,c):
        for dr,dq,t in [(0,0,1),(2,0,L),(0,1,-3*L)]:
            out[r+dr,q+dq,False]+=c*t
            out[r+dr,0,True]-=c*t
    def survive(out,r,c):
        out[r,0,True]+=c*(1+L)
        out[r+2,0,True]+=c*L
    natural(sd,0,1,beta/2)
    survive(sd,0,beta/2)
    base=[(1,0,Q(1)),(1,1,a),(3,0,b)]
    for r,q,c in base:
        natural(means,r,q,-c/2)
        for i,j,z in base:
            natural(sd,r+i,q+j,c*z*D_MAX/(32*beta))
            natural(sd,r+i,q+j+1,c*z*R_MAX/(32*beta))
    cap=[(1,h),(3,g)]
    for r,c in cap:
        survive(means,r,-c/2)
        for i,z in cap:
            survive(sd,r+i,c*z*(D_MAX+R_MAX)/(32*beta))
    return means,sd


def finite_pairs():
    """Yield the polynomials f and w in x=2d, scaled by den times 4^n."""
    by_k={k:components(*parameters(k)) for k in KVAL}
    keys=set().union(*(row for pair in by_k.values() for row in pair))
    stop={key:[0] for key in keys if not key[2]}
    for n in range(1,M):
        s=[2*i-n for i in range(n+1)]
        natural=[(comb(n,i)*v//n)**2 for i,v in enumerate(s)]
        cap=[comb(n,i)**2 for i in range(n+1)]
        for (r,q,z),row in stop.items():
            stop[r,q,z]=[v+w*x**r*n**q for v,w,x in zip(lift(row),natural,s)]
        if n<79:
            continue
        moments={}
        for key in keys:
            r,q,z=key
            row=[v*x**r*n**q for v,x in zip(cap,s)]
            if not z:
                row=[v+w for v,w in zip(row,stop[key])]
            moments[key]=homogeneous(row)
        for k,pair in by_k.items():
            terms=[[(v/Q(n)**((r-1)//2+q if j==0 else r//2-1+q),moments[r,q,z])
                    for (r,q,z),v in comps.items()] for j,comps in enumerate(pair)]
            den=lcm(*(q.denominator for line in terms for q,row in line))
            def combine(line):
                scaled=[(int(q*den),row) for q,row in line]
                return [sum(c*row[i] for c,row in scaled) for i in range(n+1)]
            f,w=map(combine,terms)
            f[0]+=den*4**n
            yield n, k, den, f, w


def finite():
    for n, k, den, f, w in finite_pairs():
        p=k*n
        loss=[p.numerator*x+4*p.denominator*y for x,y in zip(square(f),square(w))]
        for mult,shift in [(1,0),(Q(n,4)*K**2/(2*K-k),2)]:
            bound=RHO*RHO*4*p.numerator*(4**n*den)**2/mult
            poly=[0]*shift+[-bound.denominator*i for i in loss]
            poly[0]+=bound.numerator
            try:
                positive(poly,len(poly)-1)
            except ArithmeticError as e:
                raise ArithmeticError(n,k,shift,e) from e
    print("Finite caps verified.",flush=True)


def row_terms(comps,lower):
    pieces = defaultdict(Q)
    for key,val in comps.items():
        last=J if (val>0)==lower else J-1
        for l,i,b,a,e,c in blocks(*key):
            check(e>=0 and l+i<=8 and b<=8, "moment order",key,l,i,b,a,e)
            for j in range(last+1):
                factor = Q(1)
                if a is not None:
                    factor = Q(2*falls(l,i,2*j+l)[a],2*j+2*a+1)
                num=2*j+l+(a+1 if a is not None else 0)
                den=j+l
                pieces[2*j+b,num,den,e,l if a is None else 0]+=val*c*factor*((-1)**j)*U**(2*j+b)/factorial(j)
    return {k:v for k,v in pieces.items() if v}

S = J+8
DEG = 2*J+26
BASE = 2*M

def mul(poly,second):
    return [a*BASE+b*second for a,b in zip(poly+[0],[0]+poly)]

@cache
def chart(num,den,e,extra=0):
    check(num<=M and den<=S and num+S-den+e+extra<=DEG-1,"degree",num,den,e)
    v=[1<<e]
    for i in [*range(num),*range(extra)]:
        v=mul(v,BASE-2*i)
    for i in range(den,S):
        v=mul(v,BASE-2*i-1)
    for i in range(DEG-1-num-S+den-e-extra):
        v=mul(v,BASE)
    return [0]*e+v


def pair_chart(terms,scale):
    pieces = [[0]*DEG for i in range(2*J+9)]
    for (power,num,den,e,extra),coeff in terms.items():
        weight=int(coeff*scale)
        row=chart(num,den,e,extra)
        pieces[power]=[x+y*weight for x,y in zip(pieces[power],row)]
    return pieces


def large():
    for k in KVAL:
        means,sd=components(*parameters(k))
        terms=[row_terms(comps,lower) for comps,lower in [(sd,False),(means,False),(means,True)]]
        common=lcm(*(q.denominator for m in terms for q in m.values()))
        pieces=[pair_chart(m,common) for m in terms]
        base=mul(chart(0,0,0),BASE)
        print('Checking k =', k, flush=True)
        for h,tau in [(564189,126),(564190,124)]:
            # h/10^6 * (1-(tau/1000)t)
            for i,den in enumerate(base):
                d=den*common*10**9
                rows=[[h*(BASE*1000*(row[i] if i<DEG else 0)+
                        (BASE*1000-2*tau)*(row[i-1] if i else 0)) for row in poly]
                       for poly in pieces]
                wsq=square(rows[0])
                for j,f in enumerate(rows[1:]):
                    f[0]+=d
                    loss=[k.numerator*x+4*k.denominator*y for x,y in zip(square(f),wsq)]
                    for mult,shift in [(1,0),(U**2*K**2/(2*K-k),2)]:
                        con=4*RHO*RHO*k.numerator*d*d/mult
                        poly=[0]*shift+[-con.denominator*x for x in loss]
                        poly[0]+=con.numerator
                        try:
                            positive(poly,len(poly)-1)
                        except ArithmeticError as e:
                            raise ArithmeticError(k,h,i,j,shift,e) from e
    print('All cap depths from',M,'checked on u in [0,7/2].')


def rectangle(poly):
    m,n=map(max,zip(*poly))
    return max(sum(c*Q(comb(i,r)*comb(j,s),comb(m,r)*comb(n,s)*4**r)/U**(2*s)
                   for (r,s),c in poly.items() if r<=i and s<=j)
               for i in range(m+1) for j in range(n+1))


def integrate(*factors):
    # Polynomials in arguments s and T with implicit normalizations by N.
    terms={(0,0):Q(1)}
    for factor in factors:
        tmp=defaultdict(Q)
        for (r,q),weight in terms.items():
            for i,j,c in factor:
                tmp[r+i,q+j]+=c*weight
        terms=tmp
    result=defaultdict(Q)
    for (r,q),c in terms.items():
        for j,v in uncapped(r,q).items():
            result[j,q+(r-1)//2]+=c*v
    return result


def tail():
    rate=Q(86,100)
    check(Q(11,12)-Q(7,M)>rate and 15*Q(5642,10000)**2<Q(11,5)**2,"tail decay")
    check(sum((rate*U*U)**j/factorial(j) for j in range(40))>37000,"exp")
    eta=U*Q(11,5*37000)
    def bound(r):
        return eta*sum(co*U**b/Q(M)**((r+b)//2-j) for (j,b),co in survival(r).items())
    for k in KVAL:
        a,b,h,g,beta=parameters(k)
        tilt=[(0,0,1),(2,0,L),(0,1,-3*L)]
        score=[(1,0,1),(1,1,a),(3,0,b)]
        mean=integrate(score,tilt)
        check(mean.pop((0,0))==2,"leading mean")
        A={(r,j-1):v/2 for (r,j),v in mean.items() if v}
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
        cap=sum(c*d*e*bound(i+j+r) for i,c in [(0,1+L),(2,L)]
                for j,d in [(1,h),(3,abs(g))] for r,e in [(1,h),(3,abs(g))])
        mass=(1+L)*bound(0)+L*bound(2)
        def root(x):
            return Q(isqrt(int(10**16*x))+1,10**8)
        f=root(rectangle(A2))+(root(tail2*eta)+root(cap*mass))/2
        work=1+3*L/(2*U**2)
        w=(beta*work+(D_MAX*(lims[0]+cap)+R_MAX*(lims[1]+cap))/(16*beta))/2
        rho=K**2/(2*K-k)*(f*f/4+w*w/k)
        check(rho<RHO*RHO,"tail resolved")
    print("Tail verified.")


def stopping(n,j,s):
    """Integer numerator and denominator for the natural stop draw."""
    halt=s*s*(4*n+s*s-3*j)
    alive=j*j*(4*n+s*s+j)
    return halt,halt+alive


def estimate(m,flip,*,randrange):
    """Use exactly m flips with independent stop draws and fresh labels per call."""
    if type(m) is not int or m<2048:
        raise ValueError("integer budget of at least 2048 required")
    n=(m+14)//26
    a,b,h,g,_=parameters(Q(m+1,n))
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
            total+=Q(s,4)*(1+(a*j+b*s*s)/n if natural else h+g*s*s/n)
            count+=1
            j=s=0
    return min(Q(1),max(Q(0),Q(1,2)+total/count))


def scalar_checks():
    from cubic import scalar_checks as wallis_checks
    wallis_checks()
    k=KVAL[0]
    age=Q(363,1000)
    check(Q(1,3)-age+L*(Q(3,10)-age/2)<0,"stationary age")
    mix=1-Q(63,100)*(1-2*L)
    check(k-1-Q(1,79)>=24,"twelve blocks")
    check(1+(age+mix**12+Q(1,79))/(k-2)<=D_MAX and 1/(k-3)<=R_MAX,
          "variance weights")
    check(M>=120 and J%2==1 and 2*J+17<=M and
          U**2/J*(1+Q(1,J-1))**8<1,"series truncation")
    check(2*Q(86,100)*U**2>9,"exponential monotonicity")
    print("Renewal and series constants verified.",flush=True)


def moment_checks():
    """Compare direct walk probabilities and moments with the transformed flow."""
    for n in (1,2,7,12):
        for d in (Q(0),Q(1,7),Q(1,2)):
            p=Q(1,2)+d
            dist={0:Q(1)}
            leaves=[]
            old=[]
            for j in range(1,n+1):
                nxt=defaultdict(Q)
                for s,w in dist.items():
                    for x,pr in [(-1,1-p),(1,p)]:
                        t=s+x
                        num,den=stopping(n,j,t)
                        halt=w*pr*num/den
                        nxt[t]+=w*pr-halt
                        leaves.append((j,t,False,halt))
                dist=nxt
                for s,v in dist.items():
                    i=(j+s)//2
                    surv=comb(j,i)**2*(p/2)**i*((1-p)/2)**(j-i)
                    check(v==surv*(1+L*(j+s*s)/n),"survival",n,j,s)
                    old.append((j,s,False,surv*s*s/(j*j)))
                    if j==n:
                        old.append((j,s,True,surv))
            leaves.extend((n,s,True,w) for s,w in dist.items())
            for k in KVAL:
                a,b,h,g,beta=parameters(k)
                f0,w0=Q(1),Q(0)
                for j,s,cap,prob in leaves:
                    z=Q(s,4)*(h+g*s*s/n if cap else 1+(a*j+b*s*s)/n)
                    f0-=2*prob*z
                    w0+=prob*(beta*j+(D_MAX+R_MAX*j/n)*z*z/beta)/2
                for idx,terms in enumerate(components(a,b,h,g,beta)):
                    val=Q(1-idx)
                    for (r,q,cap),coef in terms.items():
                        power=q+((r-1)//2 if idx==0 else r//2-1)
                        raw=sum(prob*s**r*j**q for j,s,survive,prob in old
                                if survive or not cap)
                        val+=coef*raw/Q(n)**power
                    check(val==(f0,w0)[idx],"moments",n,d,idx)
    print("Transformed moments match direct walk probabilities.",flush=True)


def policy_checks():
    from random import Random
    for m in [2048,2065,2066,2070,3287,3313,3314,4096,10000]:
        n=(m+14)//26
        a,b,h,g,_=parameters(Q(m+1,n))
        check(n>=79 and KVAL[0]<=Q(m+1,n)<=KVAL[1],"parameter range",m)
        for natural in [True,False]:
            labels=[]
            def draw(i):
                j=len(labels)%n
                labels.append(i)
                x=1 if j%2==0 or j+1==n else -1
                return x if i<2 or i%2==0 else -x
            def stop(bound):
                return 0 if natural and len(labels)%n==0 else bound-1
            y=estimate(m,draw,randrange=stop)
            check(labels==[i//n for i in range(m)],"cap labels",m)
            s=2-n%2
            count=m//n
            score=Q(s,4)*(1+a+b*s*s/n if natural else h+g*s*s/n)
            check(y==Q(1,2)+score*(2+count%2)/count,"cap payment",m,natural)
        value=estimate(m,lambda _:1,randrange=lambda _:0)
        check(value==Q(1,2)+(1+(a+b)/n)/4,"early natural payment",m)
        def run(sign):
            rng=Random(72)
            labels=[]
            def draw(i):
                labels.append(i)
                return sign*rng.choice([-1,1])
            y=estimate(m,draw,randrange=rng.randrange)
            check(0<=y<=1 and len(labels)==m,"range and budget",m)
            return y,labels
        y,l=run(1)
        z,r=run(-1)
        check(l==r and y+z==1,"reflection",m)
    print("Tilted sampler payments, reflection and budgets verified.",flush=True)


if __name__=="__main__":
    scalar_checks()
    moment_checks()
    policy_checks()
    tail()
    finite()
    large()
