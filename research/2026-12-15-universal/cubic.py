"""Finite and asymptotic certificates for cubic balance scores."""
from collections import defaultdict
from fractions import Fraction as Q
from functools import cache
from math import comb, factorial, isqrt, lcm, prod

from aged import check, positive, square

M, J = 120, 53
K, U = 24, Q(7, 2)
RHO, DELTA = Q(5052, 10000), Q(3, 1000)
D_MAX, R_MAX = Q(10157, 10000), Q(479, 10000)

# Intercept, slope in k-24, slope in 1/N. Units of 10^-5.
# Each row contains (a,b,h,beta).
P2 = ((83924, -32942, 118040, 31598),
      (8357, -2812, 2733, 668), (0,0,0,0))
P3 = ((80319, -22014, 115293, 31963),
      (13471, -4801, 3598, 807), (0,0,0,0))
P4 = ((63866, -5481, 129299, 30471),
      (-1410, 108, 10740, 810), (139987, -95418, -21263, 10749))
P7 = ((92936, -15908, 129317, 31768),
      (3474, -946, 8410, 901), (-62557, -21696, -17015, 24544))
BIG = ((92477, -16153, 131081, 32165),
       (9885, -2318, 5215, 0), (0,0,0,0))


def parameters(n,p):
    table = P2 if n==2 else P3 if n==3 else P4 if n<7 else P7 if n<M else BIG
    return tuple(Q(n*a + (p-K*n)*b + c, 100000*n) for a,b,c in zip(*table))


def homogeneous(row):
    """Expand sum a_i (1+x)^i (1-x)^(n-i)."""
    out = [row[-1]]
    for j,c in enumerate(reversed(row[:-1]),1):
        out = [v+w+(-1)**i*comb(j,i)*c for i,(v,w) in
               enumerate(zip(out+[0],[0]+out))]
    return out


def lift(row):
    return [2*(v+w) for v,w in zip(row+[0],[0]+row)]


def finite_pairs():
    """Yield the polynomials f and w in x=2d, scaled by den times 4^n."""
    # Raw moments s_T^j T^q on natural stops, scaled by 4^n.
    moments = {(1,0),(1,1),(3,0)}
    moments.update((j,q) for j in (2,4,6) for q in range(5-j//2))
    stop = dict.fromkeys(moments,[0])
    work = [0]
    for n in range(1,M):
        s = [2*i-n for i in range(n+1)]
        prev = [comb(n-1,i)**2 for i in range(n)]
        work = lift([v+w for v,w in zip(work,prev)])
        natural = [(comb(n,i)*v//n)**2 for i,v in enumerate(s)]
        cap = [comb(n,i)**2 for i in range(n+1)]
        for (j,q),row in stop.items():
            stop[j,q] = [v+w*r**j*n**q for v,w,r in zip(lift(row),natural,s)]
        if n<2:
            continue
        r = {(j,q):homogeneous(row) for (j,q),row in stop.items()}
        c = homogeneous(work)
        h1,h2 = (homogeneous([v*w**j for v,w in zip(cap,s)]) for j in [1,2])
        for p in range(K*n-12,K*n+12):
            a,b,h,beta = parameters(n,p)
            k=Q(p,n)
            check(k>=14 and beta>0,"weights",n,p)
            D=1+((1+Q(2,n))/3+DELTA)/(k-2)
            R=1/(k-3)
            mean=[(Q(1,2),r[1,0]),(a/(2*n),r[1,1]),(b/(2*n),r[3,0]),(h/2,h1)]
            var=[(beta/2,c),((D+R)*h*h/(32*beta),h2)]
            for j,q,coeff in [(2,0,Q(1)),(2,1,2*a/n),(4,0,2*b/n),
                              (2,2,(a/n)**2),(4,1,2*a*b/n**2),(6,0,(b/n)**2)]:
                var += [(D*coeff/(32*beta),r[j,q]),(R*coeff/(32*n*beta),r[j,q+1])]
            den=lcm(*(q.denominator for q,row in mean+var))
            def combine(terms):
                scaled = [(int(q*den), v) for q,v in terms]
                return [sum(q*v[i] for q,v in scaled) for i in range(n+1)]
            f=[-v for v in combine(mean)]
            f[0]+=den*4**n
            w=combine(var)
            yield n, p, den, f, w


def finite():
    for n, p, den, f, w in finite_pairs():
        loss=[p*x+4*y for x,y in zip(square(f),square(w))]
        for mult,shift in [(1,0),(Q(p,4),2)]:
            bound=RHO*RHO*4*p*(4**n*den)**2/mult
            poly=[0]*shift+[-bound.denominator*i for i in loss]
            poly[0]+=bound.numerator
            try:
                positive(poly,len(poly)-1)
            except ArithmeticError as e:
                raise ArithmeticError(n,p,mult,e) from e
    print('Finite caps checked.',flush=True)


@cache
def survival(r):
    # L(j,r)=sum_s s^r w_{j,s}= sum coeff*(j)_l*d^b*g_{j-l}
    if not r:
        return {(0,0):Q(1)}
    out=defaultdict(Q)
    for k in range(r):
        odd=(r-k)%2
        for (l,b),a in survival(k).items():
            out[l+1,b+odd]+=Q(comb(r-1,k),2)*2**odd*a
    return dict(out)

@cache
def increments(r,q):
    # E[s_C^r C^q] by telescoping
    out=defaultdict(Q)
    for i in range(q+1):
        for j in range(r+1):
            if (i,j)==(q,r):
                continue
            odd=(r-j)%2
            c=comb(q,i)*comb(r,j)*2**odd
            for (l,b),a in survival(j).items():
                out[l,i,b+odd]+=c*a
    return dict(out)

@cache
def falls(l,q,start):
    a=[prod(range(j-l+1,j+1))*j**q for j in range(start,start+l+q+1)]
    ret=[]
    for i in range(len(a)):
        ret.append(a[0]//factorial(i))
        a=[y-x for x,y in zip(a,a[1:])]
    return ret


def components(a,b,h,beta,D,R):
    # name = (power s,power C,survival)
    means = {(1,0,False):Q(1), (1,1,False):a, (3,0,False):b,
             (1,0,True):h-1-a, (3,0,True):-b}
    means = {k:-v/2 for k,v in means.items()}
    sd = defaultdict(Q)
    for r,q,c in [(2,0,Q(1)),(2,1,2*a),(4,0,2*b),
                  (2,2,a*a),(4,1,2*a*b),(6,0,b*b)]:
        sd[r,q,False]+=D*c/(32*beta)
        sd[r,q+1,False]+=R*c/(32*beta)
        sd[r,0,True]-=(D+R)*c/(32*beta)
    sd[2,0,True]+=(D+R)*h*h/(32*beta)
    sd[0,1,False]+=beta/2
    return means,sd


def blocks(r,q,cap):
    # Terms (l, i, b, j-polynomial upper-index a, exponent e, coefficient)
    if cap:
        for (l,b),coeff in survival(r).items():
            check((r+b)%2==0,"survival parity")
            yield l,0,b,None,(r+b)//2-l,coeff
    else:
        for (l,i,b),coeff in increments(r,q).items():
            check((r+b)%2==0,"stopped parity")
            for a in range(l+i+1):
                yield l,i,b,a,q+(r+b)//2-1-a,coeff


def row_terms(comps,lower):
    pieces = defaultdict(Q)
    for key,val in comps.items():
        last=J if (val>0)==lower else J-1
        for l,i,b,a,e,c in blocks(*key):
            check(e>=0 and l+i<=6 and b<=6, "moment order",key,l,i,b,a,e)
            for j in range(last+1):
                factor = Q(1)
                if a is not None:
                    factor = Q(2*falls(l,i,2*j+l)[a],2*j+2*a+1)
                num=2*j+l+(a+1 if a is not None else 0)
                den=j+l
                pieces[2*j+b,num,den,e,l if a is None else 0]+=val*c*factor*((-1)**j)*U**(2*j+b)/factorial(j)
    return {k:v for k,v in pieces.items() if v}

S = J+6
DEG = 2*J+20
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
    pieces = [[0]*DEG for i in range(2*J+7)]
    for (power,num,den,e,extra),coeff in terms.items():
        weight=int(coeff*scale)
        row=chart(num,den,e,extra)
        pieces[power]=[x+y*weight for x,y in zip(pieces[power],row)]
    return pieces


def large():
    for P in [K*M-12, K*M+12]:
        k=Q(P,M)
        means,sd=components(*parameters(M,P),D_MAX,R_MAX)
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


@cache
def g_deriv(j):
    # G^(j)(1) = d^(-1-2j) * sum coeff[k]*(d²)^k
    out=[Q(0)]*(j+1)
    for k in range(j//2+1):
        a=(-1)**k*Q(comb(2*j-2*k,j-k),4**(j-k))*comb(j-k,k)*factorial(j)
        for i in range(j-2*k+1):
            out[2*k+i]+=a*comb(j-2*k,i)*(-2)**i
    return out


@cache
def uncapped(r,q):
    # d^(r+2q-1) * E[s_T^r T^q] is a polynomial in x=d².
    out=defaultdict(Q)
    for (l,i,b),c in increments(r,q).items():
        for j,count in enumerate(falls(l,i,l)):
            e=(r+b)//2+q-1-j
            check(e>=0 and (r+b)%2==0,"uncapped power")
            for k,coeff in enumerate(g_deriv(j)):
                out[e+k]+=c*count*coeff
    return dict(out)


def rectangle(poly):
    # Homogeneous coordinates x=X/(4(1+X)), z=Y/(U²(1+Y)).
    m,n=map(max,zip(*poly))
    return max(sum(c*Q(comb(i,r)*comb(j,s),comb(m,r)*comb(n,s)*4**r)/U**(2*s)
                   for (r,s),c in poly.items() if r<=i and s<=j)
               for i in range(m+1) for j in range(n+1))


def tail():
    check(M>=120 and 15*Q(5642,10000)**2<Q(11,5)**2,"survival prefactor")
    rate=Q(11,12)*U**2
    check(sum(rate**i/factorial(i) for i in range(32))>74000,"tail exponential")
    for P in [K*M-12, K*M+12]:
        a,b,h,beta=parameters(M,P)
        check(uncapped(1,0)=={0:2} and uncapped(1,1)=={0:Q(3,2),1:0}
              and uncapped(3,0)=={0:Q(15,2),1:-4,2:0},"mean moments")
        f=max(abs((3*a+15*b)/4-2*b*x) for x in [Q(0),Q(1,4)])/U
        lims=[]
        for extra in [0,1]:
            poly=defaultdict(Q)
            for r,q,c in [(2,0,Q(1)),(2,1,2*a),(4,0,2*b),
                          (2,2,a*a),(4,1,2*a*b),(6,0,b*b)]:
                for j,v in uncapped(r,q+extra).items():
                    poly[j,q+r//2-1+extra]+=c*v
            lims.append(rectangle(poly))
        eta=U*Q(11,5*74000)
        surv=h*h*(Q(1,2)+2*U**2)*eta
        check(lims[0]*eta<4*Q(1,100)**2 and surv*eta<4*Q(1,1000)**2,"bias tails")
        w=(beta+(D_MAX*(lims[0]+surv)+R_MAX*(lims[1]+surv))/(16*beta))/2
        f+=Q(11,1000)
        # Stronger than the tangent tests at both endpoints.
        check(Q(2411,100)*(f*f/4+Q(10,239)*w*w)<RHO*RHO,"tail resolved")
    print("Tail checked.")


def single_weight(m):
    return Q(72 * isqrt(m*10**24),10**15)


def scalar_checks():
    r=Q(72,1000)
    check(Q(1,4)+r*r < RHO*RHO and 34*r*r<=Q(9,25), "one-flip score")
    for m in range(4,35):
        b=single_weight(m)
        check(b>0 and b*b<=m*r*r, "one-flip rounding",m)
        check((m+1)*(1/(1024*b*b)+b*b/(4*m)) < RHO*RHO, "small resolved",m)
    # Wallis bounds by comparing with one finite index on both sides.
    j=12000
    w=Q(comb(2*j,j),4**j)
    c=Q(251,1000)
    check(c*(4*M+3)>=M+1 and c>Q(1,4), "Wallis monotonicity")
    check(Q(564189,1000000)**2 < (j+Q(1,4))*w*w and
          (j+c)*w*w < Q(564190,1000000)**2, "Wallis")
    check(2*Q(56418,100000)**2>Q(63,100), "renewal mass lower bound")
    check(Q(37,100)**6<DELTA, "age contraction")
    check(Q(126,1000)>=c/2 and (1-Q(124,1000*M))**2*(1+Q(1,4*M))>=1,
          "linearized Wallis bounds")
    lo,hi=K-Q(12,M),K+Q(12,M)
    check(lo==Q(239,10) and hi==Q(241,10),"k interval")
    check(1+((1+Q(2,M))/3+DELTA)/(lo-2)<=D_MAX and 1/(lo-3)<=R_MAX,
          "variance weights")
    check(J%2==1 and J>=2 and U**2/J*(1+Q(1,J-1))**6<1,"series truncation")
    print("Small budgets, renewal constants and series parameters checked.",flush=True)


def sample_moments():
    """Compare the general series with a direct walk on selected small squares."""
    means, sd=components(*parameters(M,K*M),D_MAX,R_MAX)
    for k in [2,3,5]:
        n=k*k
        d=Q(1,5)
        p=Q(1,2)+d
        dist={0:Q(1)}
        leaves=[]
        for i in range(1,n+1):
            nxt=defaultdict(Q)
            for s,w in dist.items():
                for x,v in [(-1,1-p),(1,p)]:
                    z=s+x
                    alive=w*v*i*i/(i*i+z*z)
                    nxt[z]+=alive
                    leaves.append((i,z,False,w*v-alive))
            dist=nxt
        leaves.extend((n,s,True,w) for s,w in dist.items())
        for key in [*means,*sd]:
            r,q,cap=key
            actual=sum(s**r*i**q*w for i,s,survive,w in leaves if survive or not cap)
            value=Q(0)
            for (power,num,den,e,extra),coeff in row_terms({key:Q(1)},False).items():
                if num<=n and extra<=n:
                    v=coeff*(k*d/U)**power/n**e
                    for i in [*range(num),*range(extra)]:
                        v*=1-Q(i,n)
                    for i in range(den):
                        v/=1-Q(2*i+1,2*n)
                    value+=v
            predicted=value*k**(r+2*q)*Q(comb(2*n,n),4**n)
            check(predicted==actual,"moment test",n,key)
    print("General series match direct finite-walk moments.",flush=True)


def estimate(m,flip,*,randrange):
    """Use m flips. flip(label) returns a sign in {-1,1}. Supply independent randrange."""
    if type(m) is not int or m<1:
        raise ValueError("positive integer flip budget required")

    def draw(label):
        x=flip(label)
        if type(x) is not int or x not in (-1,1):
            raise ValueError("each flip must return -1 or +1")
        return x

    if m<35:
        s=sum(draw(i) for i in range(m))
        score=Q(0) if m<4 else single_weight(m)*s/m
        return min(Q(1),max(Q(0),Q(1,2)+score))
    n=(m+13)//24
    a,b,h,_=parameters(n,m+1)
    total=Q(0)
    count=j=s=0
    for _ in range(m):
        j+=1
        s+=draw(count)
        stop=randrange(j*j+s*s)<s*s
        if stop or j==n:
            total+=Q(s,4)*(1+(a*j+b*s*s)/n if stop else h)
            count+=1
            j=s=0
    return min(Q(1),max(Q(0),Q(1,2)+total/count))


def policy_checks():
    """Check all parameter switches, both terminal cases, signs and leftover flips."""
    from random import Random

    for m in [*range(1, 150), 154, 155, 156, 2866, 2867, 2868, 3451, 10000]:
        if m < 35:
            labels=[]
            def fresh(i):
                labels.append(i)
                return 1
            def unavailable(*_):
                raise ArithmeticError("unexpected draw")
            value=estimate(m,fresh,randrange=unavailable)
            check(labels==list(range(m)), "fresh coin labels",m)
            check(value==Q(1,2)+(single_weight(m) if m>=4 else 0),"one-flip value",m)
            continue

        n=(m+13)//24
        a,b,h,_=parameters(n,m+1)
        for natural in [True,False]:
            # Alternating flips with a nonzero balance at each cap.
            # Alternate signs between calls, except on the first two.
            labels=[]
            def draw(i):
                j=len(labels)%n
                labels.append(i)
                x=1 if j%2==0 or j+1==n else -1
                return x if i<2 or i%2==0 else -x

            def stop(bound):
                return 0 if natural and len(labels)%n==0 else bound-1

            value=estimate(m,draw,randrange=stop)
            check(labels==[i//n for i in range(m)], "cap labels",m)
            s=2-n%2
            count=m//n
            score=Q(s,4)*(1+a+b*s*s/n if natural else h)
            check(value==Q(1,2)+score*(2+count%2)/count,"cap payment",m,natural)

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
    print("Cubic rule switches, clipping, reflection and cap payments checked.",flush=True)


if __name__=="__main__":
    policy_checks()
    scalar_checks()
    sample_moments()
    tail()
    finite()
    large()
