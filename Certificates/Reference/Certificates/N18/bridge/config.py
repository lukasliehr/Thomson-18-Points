"""Form a D4d-invariant Gram box in the 18-point graph."""
from pathlib import Path
import os,json
from fractions import Fraction as Q
HERE=Path(__file__).resolve().parent
OLD=Path(os.environ.get('STUDY',HERE.parents[1]))
case=OLD/'N18'
cover=json.loads((case/'cover.json').read_text())
meta=json.loads((case/'graph.json').read_text())
group=meta['automorphisms']
pairs=list(map(tuple,cover['pairs']))
orbit={i:r for r,o in enumerate(cover['orbits']) for i in o['members']}
centers=[Q(cover['orbits'][orbit[i]]['center'],10**9) for i in range(len(pairs))]
def widths(w,short=None):
    if short is None: return [(w,w)]*18
    easy={pairs.index(e) for e in [(0,1),(0,2),(0,3),(0,7),(0,11),(1,16),(3,8),(3,14)]}
    o={orbit[i] for i in easy}
    return [(short if i in o else w,)*2 for i in range(18)]
def boxes(rad,initial=None):
    if initial is None:initial=cover['initial']
    bounds=[]
    for i,(l,h) in enumerate(initial):
        a,b=rad[orbit[i]]
        u,v=centers[i]-Q(a)/1000,centers[i]+Q(b)/1000
        bounds.append((max(Q(l,10**9),u),min(Q(h,10**9),v)))
    return bounds
def config(name,bounds,c=0,L=6,D=6):
    C=Q(str(c)); pb={}; extra={}
    for i,(a,b) in enumerate(pairs):
        key=f'{a},{b}';lo,hi=bounds[i]
        assert -1<=lo<hi<1
        pb[key]=[str(lo),str(hi)]
        if C:extra[key]=[float(t) for t in (-C*centers[i]**2,2*C*centers[i],-C)]
    return dict(name=name,N=18,D=D,class_sizes=[1]*18,pair_bounds=pb,pair_extra=extra,zonal=L,minor_deg=max(L,D),box_products=False,reference=120.08446744749232)
