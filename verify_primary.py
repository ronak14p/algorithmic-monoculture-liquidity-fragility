"""Independent symbolic identities, exact rational checks and numerical experiments."""
from fractions import Fraction as F
from math import sqrt, isclose
from itertools import product
import sympy as S

count = 0
def test(ok, detail=""):
    global count
    if not ok:
        raise ArithmeticError(detail)
    count += 1

def same(a,b):
    test(S.simplify(a-b)==0,(a,b))

def close(a,b):
    test(isclose(float(a),float(b),rel_tol=1e-10,abs_tol=1e-11),(a,b))

n,v,t,u,r,m,k = S.symbols("n v t u r m k", positive=True)
x,s = S.symbols("x s",real=True)
D=v+t
B=n*v+(1+(n-1)*r)*t
A=(n+1)*v+(2+(n-1)*r)*t
b=u/S.sqrt(n*D)
p=v*S.sqrt(n*D)/(u*A)
same(A-B,D)
same(B,D+(n-1)*(v+r*t))
same(S.diff(b,r),0)
same(p*b*A,v)
pay=x*((v-p*b*(B-D))*s-p*D*x)
same(pay.subs(x,b*s)-pay,p*D*(x-b*s)**2)
same(S.diff(pay,x,2),-2*p*D)
same(p,n*b*v/(n*b*b*B+u*u))
same((n*x*x*B+u*u)-n*x*x*A,u*u-n*x*x*D)
post=v*(A-n*v)/A
profit=n*b*(v-p*b*B)
same(profit,p*u*u)
same(post,v-p*n*b*v)
a=r*t
c=v+(2-r)*t
same(A,n*(v+a)+c)
same(post-v*a/(v+a),v*v*c/((v+a)*A))
same(S.diff(post,r),n*v*v*(n-1)*t/A**2)
same(S.diff(p,r),-p*(n-1)*t/A)
for R in [0,r]:
    same(S.limit(post.subs(r,R),n,S.oo),(v*a/(v+a)).subs(r,R))
    same(S.limit(p.subs(r,R),n,S.oo),0)
for expr,limit in [(b,u/S.sqrt(n*v)),(p,S.sqrt(n*v)/(u*(n+1))),
                   (post,v/(n+1)),(profit,u*S.sqrt(n*v)/(n+1))]:
    same(S.limit(expr.subs(t,s**2),s,0,dir="+"),limit)
same((m*k)**2*v+m*k*k*t,m*k*(m*k*v+k*t))
same(B.subs({n:m*k,r:(k-1)/(m*k-1)},simultaneous=True),m*k*v+k*t)
cluster=v*(k*t+D)/(k*(m*v+t)+D)
same(cluster-v*t/(m*v+t),m*v*v*D/((m*v+t)*(k*(m*v+t)+D)))
same(S.limit(cluster,k,S.oo),v*t/(m*v+t))
for N,V,T,U,R in product([1,2,8,100],[1,3],[1,4],[1,2],[F(0),F(1,3),F(1)]):
    d=V+T
    row=d+(N-1)*(V+R*T)
    intensity=U/sqrt(N*d)
    impact=N*V*intensity/(intensity**2*N*row+U**2)
    close(impact*intensity*(d+row),V)
    close(N*intensity*(V-impact*intensity*row),U**2*impact)
    residual=V-impact*N*intensity*V
    test(residual>V*R*T/(V+R*T))
    for order in [-1,0,3]:
        def value(z):
            return z*((V-impact*intensity*(row-d))*2-impact*d*z)
        close(value(2*intensity)-value(order),impact*d*(order-2*intensity)**2)
for M,K in product([1,2,7],[1,3,20]):
    N=M*K
    total=sum(1+int(i//K==j//K) for i in range(N) for j in range(N))
    test(total==N*(N+K))
    test(F(K+2,N+K+2)>F(1,M+1))
for R in [0,F(1,2),1]:
    N=10**12
    test(abs(float(post.subs({v:1,t:1,n:N,r:R}))-R/(1+R))<1e-10)
    test(float(p.subs({v:1,t:1,n:N,r:R,u:2}))<1e-6)
    for expr in [b,p,post,profit]:
        close(expr.subs({v:1,t:F(1,10**14),n:8,r:R,u:2}),expr.subs({v:1,t:0,n:8,r:R,u:2}))
for N,R,price,var,pi in [(2,0,"1/5","3/5","4/5"),(2,F(1,2),"2/11","7/11","8/11"),
 (2,1,"1/6","2/3","2/3"),(8,0,"2/11","3/11","8/11"),
 (8,F(1,2),"4/29","13/29","16/29"),(8,1,"1/9","5/9","4/9")]:
    for expr,num in zip([b,p,post,profit],[F(2,1 if N==2 else 2)/2,price,var,pi]):
        same(expr.subs({n:N,r:R,v:1,t:1,u:2}),F(num))
print("Auction and cluster checks",count)
P,G,V,I,L,U,q,z = S.symbols("P G V I L U q z",positive=True)
H=(1-P)/2
C=(1+P)**2/(4*P)
J=P*(C-G)
T=1-G*P/(P+x)
same(V*(q*I+L/2)/(I+L)-V/2,V*(2*q-1)*I/(2*(I+L)))
same((T-x)*(P+x),J-(x-H)**2)
same(J,H**2-P*(G-1))
same(C-1,(1-P)**2/(4*P))
same(S.diff(T,x),G*P/(P+x)**2)
same((S.diff(T,x)-1).subs(G,(1-x)*(P+x)/P),2*(H-x)/(P+x))
same(S.diff(T,x,2).subs({x:H,G:C}),-4/(1+P))
same(S.diff(T,G).subs(x,H),-2*P/(1+P))
same(V*(2*(q-s)-1)/(2*U)-z,V/U*(q-(S.Rational(1,2)+U*z/V)-s))
for sign in [1,-1]:
    same(((x-H)**2-J).subs(x,H+sign*S.sqrt(J)),0)
for psi,gamma in product([F(1,4),F(1,2),F(1),F(2)],[F(1,2),F(1),F(9,8),F(3,2),F(25,16),F(2)]):
    cut=(1+psi)**2/(4*psi)
    h=(1-psi)/2
    j=psi*(cut-gamma)
    def enter(y):
        return max(0,1-gamma*psi/(psi+y))
    test((enter(0)==0)==(gamma>=1))
    roots=set() if j<0 else {y for y in [h-sqrt(j),h+sqrt(j)] if y>1e-12}
    expected=1 if gamma<1 else (0 if psi>=1 or gamma>cut else 1 if gamma in (1,cut) else 2)
    test(len(roots)==expected,(psi,gamma))
    for y in roots:
        close(enter(y),y)
        close(gamma*psi/(psi+y)**2,(1-y)/(psi+y))
        test(0<y<1)
    for y in [F(1,8),F(1,2),F(3,4)]:
        test((enter(y)>y)==((y-h)**2<j))
    for delta in [F(0),F(7,64),F(1,8),F(1,4),F(3,8)]:
        test((2*(2*(1-delta)-1)<cut)==(delta>F(1,2)-cut/4))
for g,start,target in [(1.5,.2,0),(1.5,.3,.5),(1.5,.8,.5),(2,1,0)]:
    y=start
    for _ in range(300):
        y=max(0,1-g*.25/(.25+y))
    close(y,target)
for Q,load,liq in [(F(7,8),F(3,2),[F(1,4),F(1,2)]),(F(57,64),F(25,16),[F(3,8)]),(1,2,[])]:
    test(2*(2*Q-1)==load)
    test((1+F(1,4))**2==4*F(1,4)*F(25,16))
    for y in liq:
        test(1-load/(1+4*y)==y)
test(1-F(57,64)==F(7,64))
print("Cumulative through dealer",count)
alpha,ell,E,d,w = S.symbols("alpha ell E d w",positive=True)
M=1+(n-1)*r
gain=alpha*(ell-1)*M
same((1-r)+n*r,M)
same(ell*E-d-ell*(E-d),(ell-1)*d)
same(gain-z,alpha*M*(ell-(1+z/(alpha*M))))
same(gain-z,alpha*(ell-1)*(n-1)*(r-(z/(alpha*(ell-1))-1)/(n-1)))
same(E-d/(1-w),E*(1-d/E-w)/(1-w))
same(S.summation(d*S.Rational(1,2)**k,(k,0,S.oo)),2*d)
for N,R in product([2,3,7],[F(0),F(1,4),F(1,2),F(1)]):
    W=(1-R)*S.eye(N)+R*S.ones(N)
    ones=S.ones(N,1)
    mode=1+(N-1)*R
    test(W*ones==mode*ones)
    for i in range(1,N):
        e=S.eye(N)[:,i]-S.eye(N)[:,0]
        test(W*e==(1-R)*e)
    test(max(sum(abs(y) for y in W.row(i)) for i in range(N))==mode)
    for price_impact,leverage,Z in product([F(1,8),F(1,4),F(1,2)],[2,3,5],[F(1),F(3,4)]):
        g=price_impact*(leverage-1)*mode
        test((g<Z)==(leverage<1+Z/(price_impact*mode))==(R<(Z/(price_impact*(leverage-1))-1)/(N-1)))
        if g<1:
            test((1-F(1,4)/(1-g)>0)==(g<F(3,4)))
            close(sum(.25*float(g)**i for i in range(1000)),F(1,4)/(1-g))
        else:
            test(sum(F(1,4)*g**i for i in range(4))>=1)
for R,G0 in [(0,F(1,2)),(F(1,4),F(3,4)),(F(1,2),1),(1,F(3,2))]:
    test(F(1,2)*(1+2*R)==G0)
    test((G0<1)==(R<F(1,2)))
    test((G0<F(3,4))==(R<F(1,4)))
test(sum(F(1,4)*F(3,2)**i for i in range(3))==F(19,16))
# Verify slope signs, conditioning, fold geometry, and first crossing times.
for N,R in product([1,2,8],[F(0),F(1,2),F(1)]):
    sub={v:1,n:N,u:2,t:1,r:R}
    test(bool(S.diff(p,r).subs(sub)<0)==(N>1))
    test(bool(S.diff(post,r).subs(sub)>0)==(N>1))
    cov=(1+R)*S.ones(N)+(1-R)*S.eye(N)
    e=S.ones(N,1)
    same((e.T*cov*e)[0],N*B.subs(sub))
    same((e.T*cov*e)[0]*b.subs(sub)**2+4,N*b.subs(sub)**2*A.subs(sub))
    same((1+N*R+2-R)/(N*(1+R)+3-R),post.subs(sub))
for P0 in [F(1,4),F(1,2),F(3,4)]:
    h0=(1-P0)/2
    c0=(1+P0)**2/(4*P0)
    test(c0>1 and h0>0)
    test(1-c0*P0/(P0+h0)==h0)
    test(c0*P0/(P0+h0)**2==1)
    test(-2*c0*P0/(P0+h0)**3==-4/(1+P0))
    test(-P0/(P0+h0)==-2*P0/(1+P0))
    test(c0>1-h0)
    for eps in [F(1,10**4),F(1,10**8)]:
        y=h0+sqrt(P0*eps)
        close(1-(c0-eps)*P0/(P0+y),y)
        test(y>h0 and y-h0<sqrt(eps))
for Q,Y in [(F(7,8),1),(F(57,64),F(3,2)),(1,0)]:
    ask=4*(Q+Y/2)/(1+Y)
    test(ask-2==2*(2*Q-1)/(1+Y))
    test(max(0,4*(1-(ask-2)))==Y)
for ratio,waves in [(F(1),4),(F(3,2),3)]:
    sums=[sum(F(1,4)*ratio**i for i in range(k)) for k in range(waves+1)]
    test(sums[-2]<1<=sums[-1])
test(F(1,2)-F(1,4)==F(1,4))
test(3-F(1,4)-3*(1-F(1,4))==F(1,2))
test(F(1,4)/(1-F(3,4))==1)
test(4*F(3,8)==F(3,2))
test(1-F(3,4)==F(1,4))
print("PASS",count,"checks")
