"""Small rational cross-checks for the N18 geometric reduction.
This is supplementary. The polynomial positivity proofs must be replayed separately.
"""
from pathlib import Path
from fractions import Fraction as Q
from collections import Counter, defaultdict
from itertools import combinations, product
from math import comb
import json, os

if not __debug__:
    raise RuntimeError("Run with Python assertions enabled")
ROOT=Path(os.environ.get("STUDY_ROOT",Path(__file__).resolve().parents[2]))
A=Q(37,100)
B=Q(93,125)
U=Q(12008446745,10**8)


def read(path):
    return json.loads((ROOT/path).read_text(),parse_float=Q)


def cross():
    w=read("cross/N18-mixed.json")
    n,*geo=w["geometry"]
    a,b,t,c,lam,side,diag=map(lambda x:Q(x,10000),geo)
    assert n==18 and a==Q(35,100) and b==B and Q(w['a2'],10000)==A
    assert w["mu"]>=0 and w["sigma"]>=0
    p,h=(1+a)/2,t*t
    assert p>b*b and (1+2*A)/3>b*b
    assert (p+(1-p)*t)**2/(p+(1-p)*h)>b*b/p
    # Lower estimate for the squared-norm difference divided by X+Y.
    linear=p*(1-p)-2*p*c
    mixed=(1-p)**2-2*p*c
    assert linear+min(0,mixed)*h/2-c*c*2*h*(1+h/2)**2>0
    assert (1-h)*p/b>=lam>0 and diag>=2*b*b/p-1
    d=(b-side)/4
    assert 0<d<=2*c and p+2*c*d/(2*c+d)>=b
    # Use the cyclic labels 0,1,2,3 for the four marked points.
    def kind(i,j):
        i,j=sorted((i,j))
        if i>=4:return "Y"
        if j>=4:return "X"
        return "D" if (j-i)==2 else "S"
    def pattern(edges):
        return next(key for key in w["C"] if Counter(key)==Counter(edges))
    triples=Counter()
    incidence=defaultdict(Counter)
    for tri in combinations(range(n),3):
        edges=list(combinations(tri,2))
        key=pattern([kind(*e) for e in edges])
        triples[key]+=1
        for e in edges:incidence[e][key]+=1
    assert triples==dict(SSD=4,SXX=56,DXX=28,XXY=364,YYY=364)
    joint={}
    for e,counts in incidence.items():
        assert sum(counts.values())==16 and joint.setdefault(kind(*e),counts)==counts
    assert joint["D"]=={"SSD":2,"DXX":14}
    unit=2**w["scale"]
    bare=sum(Q(num*w["C"][key],unit) for key,num in triples.items())
    bare-=sum(Q((4 if i==0 else 14)*sum(c*c for c in row),unit**2)
              for F in w["zonal"] for i,row in enumerate(F))
    assert bare>U+Q(269348,10**9)
    print("PASS mixed crossing geometry, all pair incidences, zero-loss bound above 120.084736798")


def azimuth():
    assert 0<A<B<1
    # Difference after squaring C(p,q)<cos(beta/2).
    margin=min((1+2*A)/(2+2*A)-(B-x*y)**2/((1-x*x)*(1-y*y))
               for x,y in product((A,B),repeat=2))
    assert margin>0
    assert (A-A*A)/(1-A*A)==A/(1+A)
    print("PASS azimuth corners, minimum squared-cosine margin",margin)


def definite(M):
    assert all(list(col)==row for col,row in zip(zip(*M),M))
    assert all(type(x) is int for row in M for x in row)
    # Bareiss elimination, positive leading principal minors.
    prev=1
    for i in range(len(M)):
        p=M[i][i]
        assert p>0
        for j in range(i+1,len(M)):
            for k in range(i+1,len(M)):
                v=p*M[j][k]-M[i][k]*M[j][i]
                assert v%prev==0
                M[j][k]=v//prev
        prev=p


def common():
    assert read("separation/p18.json")["U"]==U
    sep=read("separation/cert18.json")
    assert sep["N"]==18
    b=sep["initial"]["top"]
    for a,_ in sep["upper"]:
        assert -1<a<b<1
        b=a
    assert b==B
    gap=read("separation/gap18_370.json")
    assert gap["theta"]==A
    bands=defaultdict(list)
    left=gap["start"]
    for right,_ in gap["rows"]:
        assert left<right
        bands[0].append((left,right))
        left=right
    assert left==gap['end']
    totals=0
    for common,knots in ((0,[-18,-16,-14,-12,-8]),(0,[56,58,60]),(1,list(range(25,46,2)))):
        for t in knots:
            if common: fn="exact12" if t==37 else f"exact.{t}"
            else: fn="noneexact"+("-" if t<0 else "")+f".{abs(t):02d}"
            q=read("threepoint/"+fn+".json")
            assert (q["N"],q["K"],q["H"],q["top"],q["theta"],q["t"],q["common"])==(18,12,12,B,A,Q(t,100),common)
            assert Q(816*q["bound"],2**52)>U and min(q['leg'])>=0
            assert len(q["blocks"])==13 and len(q['leg'])==len(q['force'])==12
            for k,F in enumerate(q["blocks"]):
                n=14-k+(k>0)
                assert len(F)==n and all(len(row)==n for row in F)
                definite(F)
                totals+=1
        bands[common].extend((Q(a,100),Q(b,100)) for a,b in zip(knots,knots[1:]))
    for m,expected in [(0,(Q(-18,100),Q(60,100))),(1,(Q(25,100),Q(45,100)))]:
        vals=sorted(bands[m])
        assert all(u[1]==v[0] for u,v in zip(vals,vals[1:]))
        assert (vals[0][0],vals[-1][1])==expected
    assert totals==247
    print("PASS cap, exact band joins, 19 witnesses and 247 positive definite blocks")


def arithmetic():
    # Bound accumulation and products of dyadic subdivision, including losses.
    n=52
    contributions=n**4+n
    limit=2**75+n**3+2*71*contributions
    assert limit<2**76
    assert max(comb(i,i//2) for i in range(n))*limit<2**127
    assert (800*2**24)**2*2**35+320000*2**48<2**127
    assert 6*(2**35)**3<2**127
    # Coefficient sizes accepted by separation/marked.cpp.
    unit,cap,det=2**30,2**57,2**34
    root=2**32+1
    assert root**2>unit*det
    v=cap*unit+2*cap*root
    w=det*unit+root**2
    assert 2*root*v+cap*w<2**127
    assert (Q(286,400)**2<2-2*B and Q(800,400)==2)
    assert Q(2,16*17)==Q(18,3*816)
    print("PASS marked and unmarked signed 128-bit product bounds")


if __name__=="__main__":
    cross()
    azimuth()
    common()
    arithmetic()
