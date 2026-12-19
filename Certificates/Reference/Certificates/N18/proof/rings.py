"""Small independent check of the two-variable critical point and its energy.
The proof of globality is separate. All comparisons use Arb ball enclosures.
"""
from flint import arb as A,ctx
from itertools import combinations
if not __debug__:raise RuntimeError('Assertions required')
ctx.prec=620
D=10**90
lo=[675147168450299624849663852419670019158890846107568140591326686466757355836231154481285087,
    203410424343164995954981158919754598129978946013988007288443337501338158472157597407654700]
floorE=1200844674474923186430879863802260987762809341873729040434494099583336579326092259505532346126945306232
def compute(a,b):
    # A vertex has height z, horizontal radius r, longitude k*pi/4 and
    # a height derivative vector v. The two poles have fixed zero radii.
    points=[(A(sign),A(0),0,(0,0)) for sign in (-1,1)]
    for h,v,k in ((a,(1,0),0),(b,(0,1),1),(-b,(0,-1),0),(-a,(-1,0),1)):
        r=(1-h*h).sqrt()
        for j in range(4):points.append((h,r,k+2*j,v))
    root=A(2).sqrt()/2
    cos=(1,root,0,-root,-1,-root,0,root)
    E=A(0);g=[A(0),A(0)];H=[[A(0),A(0)] for i in range(2)]
    for (z,r,k,v),(y,s,l,w) in combinations(points,2):
        c=cos[(k-l)%8]
        t=z*y+c*r*s
        assert t<1
        f=1/(2-2*t).sqrt()
        E+=f
        # The first and second derivatives of r(z) are -z/r and -1/r^3.
        u=[-z*v[i]/r if v[i] else A(0) for i in range(2)]
        q=[-y*w[i]/s if w[i] else A(0) for i in range(2)]
        dt=[v[i]*y+z*w[i]+c*(u[i]*s+r*q[i]) for i in range(2)]
        for i in range(2):
            g[i]+=f**3*dt[i]
            for j in range(2):
                dr=-v[i]*v[j]/r**3 if v[i]*v[j] else A(0)
                ds=-w[i]*w[j]/s**3 if w[i]*w[j] else A(0)
                ddt=v[i]*w[j]+v[j]*w[i]+c*(dr*s+u[i]*q[j]+u[j]*q[i]+r*ds)
                H[i][j]+=3*f**5*dt[i]*dt[j]+f**3*ddt
    return E,g,H
def check():
    a,b=A('.6755','.000501'),A('.2035','.000501')
    assert a.contains(A(675)/1000) and a.contains(A(676)/1000)
    assert b.contains(A(203)/1000) and b.contains(A(204)/1000)
    _,_,H=compute(a,b)
    print('Hessian on large rectangle',H)
    assert H[0][0]>1 and (H[0][0]-1)*(H[1][1]-1)>H[0][1]**2
    x=[A(2*v+1)/(2*D) for v in lo]
    E,g,_=compute(*x)
    r=A(1)/(2*D)
    box=[y+A(0,r) for y in x]
    _,_,H=compute(*box)
    print('Midpoint gradient',g)
    print('Hessian on small rectangle',H)
    assert A(675)/1000<box[0]<A(676)/1000
    assert A(203)/1000<box[1]<A(204)/1000
    # T(x) = x - R grad E(x) is a contraction of the closed small square.
    R=[[A(v)/6647 for v in row] for row in ((48,-29),(-29,156))]
    assert 156*48-29*29==6647
    for i in range(2):
        shift=abs(sum(R[i][j]*g[j] for j in range(2)))
        scale=sum(abs(int(i==k)-sum(R[i][j]*H[j][k] for j in range(2))) for k in range(2))
        print('Relative center displacement and row norm',i,(shift/r).str(10),scale.str(10))
        assert scale<A(12)/1000 and shift<A(845)*r/1000 and shift+scale*r<r
    assert E-A('1e-170')>A(floorE)/10**100 and E<A(floorE+1)/10**100
    assert (g[0]**2+g[1]**2)/2<A('1e-170')
    print('PASS unique two-height critical point, height and energy enclosures')
if __name__=='__main__':check()
