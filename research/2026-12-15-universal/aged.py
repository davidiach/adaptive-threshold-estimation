"""Exact certificate for the renewal-age bound on the balance walk."""
from fractions import Fraction as Q
from math import comb, factorial, lcm
from functools import cache

comb=cache(comb)
M, J = 72, 35
K, RHO, BETA = Q(16), Q(5055, 10000), Q(27,100)
DELTA = Q(3,1000)
D_MAX, R_MAX = Q(1025,1000), Q(78,1000)


def weights(d, r):
    """Coefficients of c, t*c, J/N, -N*g_N, -N*g_{N-1}, and the bonus variance."""
    b=32*BETA
    return (BETA/2+3*d/b,4*r/b,9*r/b,4*(d+r)/b,r/b,(d+r)/b)


def bonus(k):
    return Q(65,1000) + Q(12,100)*(k-K)


def delta(t):
    return (1+2*t)/3+DELTA


def check(test, *where):
    if not test:
        raise ArithmeticError(where)


def product(factors):
    """Polynomial given by linear factors."""
    p = [1]
    for a,b in factors:
        p = [a*x+b*y for x,y in zip(p+[0], [0]+p)]
    return p


def square(p):
    q = [0]*(2*len(p)-1)
    for i, a in enumerate(p):
        if a:
            for j,b in enumerate(p):
                if b:
                    q[i+j] += a*b
    return q


def transform(coeffs):
    """Coefficients of (1+x)^n p(x/(1+x)) by triangular additions."""
    row = list(coeffs)
    for i in range(1,len(row)):
        for j in range(i,0,-1):
            row[j] += row[j-1]
    return row


def positive(p,n,depth=0):
    """Check [0,1] via homogeneous coordinates, with midpoint subdivision."""
    if depth==0:
        p = transform(p)
    if min(p)>=0:
        return
    check(depth < 12,"interval split",depth)
    # Substituting x/(2+x) and 1+2x for x in the homogenized chart.
    left=[v << (n-i) for i,v in enumerate(transform(p))]
    right=[v << i for i,v in enumerate(reversed(transform(reversed(p))))]
    positive(left,n,depth+1)
    positive(right,n,depth+1)


def finite():
    # Coefficients in z=2d, scaled by 4^n.
    g,c,j=[1],[0],[0]
    for n in range(1,M):
        t=4**n
        prev=[4*i for i in g]
        g=[(-1)**r*comb(2*n-2*r,n-r)*comb(n-r,r) if i%2==0 else 0
           for i in range(n+1) for r in [i//2]]
        c=[4*x+y for x,y in zip(c,prev)]+[0]
        j=[4*x+(n-1)*y for x,y in zip(j,prev)]+[0]
        prev.append(0)
        if n<3:
            continue
        lo=max(52,16*n-8)
        hi=16*n+7
        for p in range(lo,hi+1):
            k=Q(p,n)
            check(k>=14,"renewal mixing",p,n)
            a=bonus(k)
            L,T,U,V,F,W=weights(1+delta(Q(1,n))/(k-2),1/(k-3))
            den=[L+T/n,U/n,V,F,W*a*(2+a)]
            h=lcm(4*a.denominator,*(x.denominator for x in den))
            l,u,v,f,w=[int(x*h) for x in den]
            b=[t*h]+[-(h//2)*x-int(h*a/4)*n*y for x,y in zip(c,prev)]
            s=[l*x+u*r-n*(v*z+f*y)+w*n*n*(y-z) for x,r,y,z in zip(c,j,prev,g)]+[0]
            loss=[p*x+4*y for x,y in zip(square(b),square(s))]
            for mult,shift in [(1,0),(Q(p,4),2)]:
                bound=RHO*RHO*4*p*(t*h)**2/mult
                poly=[0]*shift+[-bound.denominator*i for i in loss]
                poly[0]+=bound.numerator
                try:
                    positive(poly,len(poly)-1)
                except ArithmeticError as e:
                    raise ArithmeticError(n,p,a,mult,e) from e
    print('Finite caps checked.')


def large_rows(lower):
    # Transform t in [0,1/M] to t=z/[M(1+z)] with common degree 2J+4.
    # A tuple for 1-r*t stores the coefficients of 6M(1+z)(1-r*t).
    a=6*M
    flat=(a,a)
    def I(i):
        return a,a-6*i
    def D(i):
        return a,a-6*i-3
    r=2*J+4
    def p(*seq):
        return product([*seq]+[flat]*(r-len(seq)))
    base=p(*(D(i) for i in range(J+1)))
    h=(a,a-1) if lower else flat
    terms=[]
    for j in range(J+1):
        pre=[h]+[I(i) for i in range(2*j)]+[D(i) for i in range(j+1,J+1)]
        terms.append((p(*pre,D(j),I(2*j)),p(*pre,D(j),I(2*j),(0,6)),
                      p(*pre,D(j)),p(*pre,I(2*j)),p(*pre)))
    for i,d in enumerate(base):
        yield d, [tuple(t[i] for t in entry) for entry in terms]


def large():
    L,T,U,V,F,W=weights(D_MAX,R_MAX)
    for k in [K-K/(2*M),K+K/(2*M)]:
        a=bonus(k)
        f=RHO*RHO*4*k
        r=f*(2*K-k)/(K*K)
        for lower,H in [(True,Q(56418,100000)),(False,Q(5642,10000))]:
            scales=[]
            for j in range(J+1):
                scale=H*(-9)**j/factorial(j)
                cc=scale*Q(2,2*j+1)
                scales.append((cc,scale*a/2,cc*(L+U*Q(2*j+1,2*j+3)),cc*(T+U*Q(2*j-1,2*j+3)),
                               -scale*V,-scale*F,scale*W*a*(2+a)*Q(1-2*j,2)))
            common=lcm(*(q.denominator for line in scales for q in line))
            scales=[[int(v*common) for v in line] for line in scales]
            for i,(d,terms) in enumerate(large_rows(lower)):
                sm,sv=[],[]
                for j,((c,tc,g,gm,dif),(s1,s2,s3,s4,s5,s6,s7)) in enumerate(zip(terms,scales)):
                    sm.extend([-3*(c*s1+gm*s2),0])
                    sv.extend([(c*s3+tc*s4 if j<J else 0)+g*s5+gm*s6+dif*s7,0])
                for cap in [J-1,J]:
                    b=[d*common]+sm[:2*cap+1]
                    b=b+[0]*(len(sv)-len(b))
                    loss=[k.numerator*x+4*k.denominator*y for x,y in zip(square(b),square(sv))]
                    for bound,shift,v in [(f,0,1),(r,2,9)]:
                        con=bound*k.denominator*(d*common)**2/v
                        poly=[0]*shift+[-con.denominator*x for x in loss]
                        poly[0]+=con.numerator
                        try:
                            positive(poly,len(poly)-1)
                        except ArithmeticError as e:
                            raise ArithmeticError(k,lower,i,cap,shift,e) from e
    print('All cap depths from',M,'checked on u in [0,3].')


def scalar_checks():
    # A one-flip score per item for the first fifty budgets.
    r=Q(74,1000)
    check(Q(1,4)+r*r < RHO*RHO, "small unresolved")
    check(50*r*r <= Q(9,25), "one-flip scale")
    for m in range(4,51):
        check((m+1)*(1/(1024*m*r*r)+r*r/4) < RHO*RHO, "small resolved",m)
    # Wallis bounds by comparing with one finite index on both sides.
    j=12000
    w=Q(comb(2*j,j),4**j)
    check(Q(56418,100000)**2<j*w*w and (j+Q(1,3))*w*w<Q(5642,10000)**2,"Wallis")
    check(J%2==1 and 2*J+1<M and J>10,"series")
    # For y>=9 use g_{N-1} <= b_{floor(N/5)-1} exp(-4 y/5).
    check(M>=60 and 6*Q(5642,10000)**2 < Q(9,4), "tail-prefactor")
    check(sum(Q(36,5)**i/factorial(i) for i in range(25)) > 1300, "exp(7.2)")
    check(sum(Q(9)**i/factorial(i) for i in range(25)) > 8000, "exp(9)")
    lo,hi=K-K/(2*M),K+K/(2*M)
    check(1+delta(Q(1,M))/(lo-2)<=D_MAX and 1/(lo-3)<=R_MAX,"weight bounds")
    check(lo>=15 and hi<=17,"tail k")
    A=Q(8,100)
    check(0<=bonus(lo)<=bonus(hi)<=A,"tail bonus")
    b=Q(3,8000)+A/2*Q(3*9,2*1300)
    L,T,U,V,F,W=weights(D_MAX,R_MAX)
    v=L+T/M+U/18+W*A*(2+A)*Q(3*3*37,4*1300)
    check(17*b*b/4+v*v < RHO*RHO,"tail resolved")
    check((1-Q(63,100))**6 < DELTA,"age contraction")
    check(2*Q(56418,100000)**2>Q(63,100),"renewal mass lower bound")
    print("Small budgets, renewal bounds, Wallis enclosures and tail constants checked.")


if __name__=="__main__":
    scalar_checks()
    finite()
    large()
