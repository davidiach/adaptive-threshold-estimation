"""Cross-check transformed factorization against direct two-step binomial sums."""
import finite as f
from math import comb,isqrt


def direct(m, x, y, loss):
    """Integer-scaled expectation for signed drifts x/D, y/D."""
    j,switch = f.pilot(m)
    n = m-j
    def probs(drift,r):
        return [comb(r,i)*(f.D+drift)**i*(f.D-drift)**(r-i) for i in range(r+1)]
    z=[f.score(m,k) for k in range(m+1)]
    pay=[(f.S-a)**2 for a in z] if loss else z
    same,other = probs(x,n),probs(y,n)
    total=0
    for i,weight in enumerate(probs(x,j)):
        final = other if i in switch else same
        total += weight*sum(a*b for a,b in zip(final,pay[i:]))
    denom = (2*f.D)**m*(f.S**2 if loss else f.S)
    return f.Q(total,denom)

def cross(m):
    tau,top = isqrt(4*f.D**2//(m+1)),isqrt(9*f.D**2//m)+1
    for loss in [False,True]:
        u,v = f.rows(m,loss)
        limits = [(0,0),(top,len(u)-1)]
        if loss:limits.append((tau,f.ORDER+1))
        for x,i in limits:
            for y,j in limits:
                t = direct(m,x,y,loss) + direct(m,y,x,loss)
                pairs = list(zip(u[i],v[j]))
                if loss:
                    t*=f.Q(max(x,tau)*max(y,tau),tau**2)
                    pairs.extend(zip(u[j],v[i]))
                else:
                    t+=direct(m,x,-y,loss)+direct(m,-y,x,loss)
                    pairs.append(pairs[0])
                center=sum(a*b for a,b in pairs)
                upper=sum(f.upper(a,b) for a,b in pairs)
                f.check(abs(t*f.G**2-center)<=upper-center,m,x,y,loss)
if __name__=="__main__":
    for m in (39,40,44,55,80,95,111,128,255,256):
        cross(m)
    print("130 exact two-label binomial expectations agree with the endpoint bounds.")
