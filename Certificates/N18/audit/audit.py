"""Small independent consistency checks on the graph, valence and rank arguments.
No graph search or numerical eigensolver is run here.
"""
from pathlib import Path
from fractions import Fraction as Q
import hashlib, itertools, json, os, re, sys
from math import comb, lcm

if not __debug__:
    raise RuntimeError("Run with Python assertions enabled")
HERE = Path(__file__).resolve().parent
ROOT = Path(os.environ.get("STUDY_ROOT", HERE.parents[1]))
INNER = HERE.parent / "innerwork"
sys.path.insert(0,str(INNER))
from curves import Shares, domain, lower_support

A, B = Q(37,100), Q(93,125)
GRID, SCALE = 2**10, 2**38

def valence():
    for d,tag in [(3,"final3"),(7,"final7")]:
        data=json.loads((ROOT/"valence"/(tag+".json")).read_text())
        assert (data["n"],data["d"],data["exact"])==(18,d,0)
        assert Q(data["theta"])==A and Q(data["cap"])==B
        assert not data.get("link")
        # Independently count the shares in the four triple classes.
        counts=[0]*4
        adj_pairs={p:Q(0) for p in itertools.combinations(range(18),2)}
        pole_shift=[0]*18
        for i,j,k in itertools.combinations(range(18),3):
            if i==0:
                counts[(j>d)+(k>d)]+=1
                for u,v in ((j,k),(k,j)):
                    adj_pairs[0,u]+=Q(1,16)
                    pole_shift[u]+= -(17-d-(u>d)) if v<=d else d-(u<=d)
            else:
                counts[3]+=1
                for pair in ((i,j),(i,k),(j,k)):
                    adj_pairs[pair]+=Q(1,15)
        assert not any(pole_shift)
        assert set(adj_pairs.values())=={1}
        assert counts==[comb(d,2),d*(17-d),comb(17-d,2),comb(17,3)]
    print("PASS both valence exclusions, box thresholds, pair counts and cancelling shifts")

def hist():
    file=(ROOT/"special/hist18.h").read_bytes()
    assert hashlib.sha256(file).hexdigest()=="93c202134f1b0be490b1807afaefc678ad60ba6399752adac0b81b27ed0d0ef3"
    v=list(map(int,re.findall(rb"(-?\d+)LL",file)))
    assert len(v)==9*71
    bound=max(abs(v[i])+153*max(map(abs,v[9+i::9])) for i in range(9))
    assert bound<2**63
    assert 4*(17-4)<64 and 4*(11-4)<64 and 4*(6-4)<32
    print("PASS histogram accumulator absolute bound",bound)

def cheb(x,n):
    if n==0:return Q(1)
    a,b=Q(1),x
    for _ in range(1,n):a,b=b,2*x*b-a
    return b

def interpolate(vals):
    # Lagrange interpolation through the integers 0,...,7.
    out=[Q(0)]*8
    for i,val in enumerate(vals):
        term=[val]
        for j in range(8):
            if i==j:continue
            term=[(a-j*b)/(i-j) for a,b in zip([0]+term,term+[0])]
        out=[a+b for a,b in zip(out,term)]
    return out

def coefs(raw,e,d,c):
    a,b=((Q(-1),A),(A,B))[e]
    counts=[16-(d-2*e-c), d-2*e-2*c, c]
    assert sum(counts)==16 and min(counts)>=0
    shares=raw["shares"][e]
    k=[-sum(w*q for w,q in zip(counts,col))*Q(100,2**raw['scale']) for col in zip(*shares)]
    def val(t):
        x=(2*t-(a+b))/(b-a)
        return sum(q*cheb(x,j) for j,q in enumerate(k))-t*t
    return interpolate([val(Q(j,GRID)) for j in range(8)])

# For a polynomial P(X), its degree-7 Bernstein ordinate i on [u,u+1]
# is its symmetric multiaffine polar form on 7-i copies of u and i copies
# of u+1. The contribution from X^d averages over all d-element subsets.
WEIGHTS=[[(p,d-p,comb(i,p)*comb(7-i,d-p),d)
          for d in range(8) for p in range(max(0,d+i-7),min(i,d)+1)]
         for i in range(8)]

def check_lines(poly,nodes):
    den=lcm(*(q.denominator*comb(7,j) for j,q in enumerate(poly)))
    v=[int(q*den*SCALE/comb(7,j)) for j,q in enumerate(poly)]
    total=0
    for (a,y),(b,z) in zip(nodes,nodes[1:]):
        assert a<b
        for u in range(a,b):
            L=(b-u)*y+(u-a)*z
            U=L+z-y
            p0=[u**q for q in range(8)]
            p1=[(u+1)**q for q in range(8)]
            for i,terms in enumerate(WEIGHTS):
                val=sum(v[d]*r*p1[s]*p0[t] for s,t,r,d in terms)
                assert 7*(b-a)*val >= den*((7-i)*L+i*U)
            total+=1
    return total

def supports():
    file=INNER/"shares.json"
    seed=json.loads(file.read_text())
    model=Shares(file)
    labels=vertices=cells=0
    for e in range(2):
        for d in range(8,13):
            for c in range(7-4*e):
                if 2*(e+c)>d:continue
                poly=coefs(seed,e,d,c)
                proposed=model.pair(e,c,d,100)
                assert poly==proposed
                lo,hi=domain(e,c)
                bot,top=((Q(-1),A),(A,B))[e]
                if c==0:
                    if e:bot=Q(3,5)
                    else:top=Q(-9,50)
                if c==1:
                    if e:bot=Q(9,20)
                    else:top=Q(1,4)
                if c:bot=max(bot,2*c*A*A/(1+(c-1)*B)-1)
                assert lo<=bot*GRID<top*GRID<=hi
                pts=lower_support(proposed,lo,hi)
                assert pts[0][0]==lo and pts[-1][0]==hi
                for (u,p),(v,q),(w,r) in zip(pts,pts[1:],pts[2:]):
                    assert (q-p)*(w-v)<(r-q)*(v-u)
                labels+=1;vertices+=len(pts)
                cells+=check_lines(poly,pts)
    assert SCALE*2//(GRID*2**24)==32 and SCALE*2048==2**49
    print("PASS",labels,"supports,",vertices,"vertices,",cells,"grid cells,",8*cells,"polar inequalities")

if __name__=="__main__":
    hist()
    valence()
    supports()
