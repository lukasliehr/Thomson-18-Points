"""Generate or check the N18 candidate-cell exterior as exact, closed slabs.
An optional second check verifies feasible high-energy trial configurations.
These trials bound slab infima from ABOVE and have no role in the cover.
"""
from pathlib import Path
from itertools import combinations
from fractions import Fraction as Q
import json,sys
from local import normed,A,M
if not __debug__: raise RuntimeError('Assertions must be enabled')
n=18
folder=Path('N18')
pairs=list(combinations(range(n),2))
def build():
    meta=json.loads((folder/'graph.json').read_text())
    adj=meta['adjacency']
    assert meta['threshold_milli']==370 and meta['edges']==48
    rows=[[A(int(v)) for v in s.split()] for s in (folder/'reference.txt').read_text().splitlines()]
    P=M(normed(rows)); G=P*P.transpose()
    unit=10**9
    half=31999000
    intervals=[]; orbits=[]
    for i,j in pairs:
        c=sum(x*y for x,y in zip(adj[i],adj[j]))
        if adj[i][j]:
            assert c==2
            lo,hi=370000000,744000000
        else:
            lo=int(unit*(2*c*Q(37,100)**2/(1+(c-1)*Q(744,1000))-1)//1) if c else -unit
            hi=-180000000 if not c else (250000000 if c==1 else 350000000)
        assert G[i,j]>=A(lo)/unit-A('1e-80') and G[i,j]<=A(hi)/unit
        intervals.append([lo,hi])
    used=set()
    for o in meta['pair_orbits']:
        i,j=o['pair']; center=int((G[i,j]*unit+A('0.5')).floor().unique_fmpz())
        members=sorted(pairs.index(tuple(p)) for p in o['entries'])
        assert not used.intersection(members)
        used.update(members)
        for k in members:
            a,b=pairs[k]
            assert abs(G[a,b]-A(center)/unit)<A('1e-9')
            assert intervals[k]==intervals[members[0]]
            assert any(sorted((perm[a],perm[b]))==[i,j] for perm in meta['automorphisms'])
        orbits.append(dict(center=center,members=members))
    assert len(used)==153 and len(orbits)==18
    limits=[v.copy() for v in intervals]
    # Cut the furthest excursions first, with inward rounding at the stopping box.
    tasks=[]
    for num,o in enumerate(orbits):
        c=o['center']; r=o['members'][0]
        for side in (0,1):
            bound=c+(2*side-1)*half
            distance=(2*side-1)*(intervals[r][side]-bound)
            if distance>0:tasks.append((distance,num,side,bound))
    cuts=[]
    for _,num,side,bound in sorted(tasks,reverse=True):
        one=orbits[num]; r=one['members'][0]
        assert limits[r][0]<bound<limits[r][1]
        cuts.append(dict(orbit=num,pair_index=r,side=('low','high')[side],boundary=bound))
        for k in one['members']:limits[k][side]=bound
    for (i,j),(lo,hi) in zip(pairs,limits):
        assert lo<=hi and G[i,j]-A(lo)/unit<A('.0319991') and A(hi)/unit-G[i,j]<A('.0319991')
    return dict(unit=unit,pairs=[list(p) for p in pairs],initial=intervals,orbits=orbits,cuts=cuts,terminal=limits)
def slabs(data):
    limits=[v.copy() for v in data['initial']]
    for cut in data['cuts']:
        o=data['orbits'][cut['orbit']]
        r=cut['pair_index']; side=int(cut['side']=='high')
        out=[v.copy() for v in limits]
        out[r][1-side]=cut['boundary']
        yield out
        for k in o['members']:limits[k][side]=cut['boundary']
    assert limits==data['terminal']
def impossible(box,unit):
    # A third point with large projections towards both endpoints would
    # violate (x_k·(x_i+x_j))^2 <= 2+2t_ij.
    for ind,(i,j) in enumerate(pairs):
        for k in range(n):
            if k in (i,j):continue
            u=box[pairs.index(tuple(sorted((i,k))))][0]
            v=box[pairs.index(tuple(sorted((j,k))))][0]
            if u+v>0 and (u+v)**2>2*unit*(unit+box[ind][1]):
                return i,j,k
    return None

def check_trials(data):
    trials=json.loads((folder/'slab_trials.json').read_text())
    assert len(trials)==len(data['cuts'])
    results=[]
    for index,(record,box) in enumerate(zip(trials,slabs(data))):
        assert record['id']==index
        if 'empty' in record:
            assert list(impossible(box,data['unit']))==record['empty']
            print('Excluded geometrically',index,record['empty'])
            continue
        rows=record['integer_rows']
        assert len(rows)==n and all(len(r)==3 and all(type(v)==int for v in r) for r in rows)
        X=M(normed([[A(v) for v in r] for r in rows]))
        G=X*X.transpose(); E=A(0)
        for (i,j),(lo,hi) in zip(pairs,box):
            # Lower endpoint -1 follows from the unit norms.
            assert lo==-data['unit'] or G[i,j]>A(lo)/data['unit'],(index,i,j,'lo')
            assert G[i,j]<A(hi)/data['unit'],(index,i,j,'hi')
            E+=1/(2-2*G[i,j]).sqrt()
        u=record['upper_e12']
        assert E<A(u)/10**12
        results.append((u,index))
    print(len(results),'trial upper bounds checked, smallest (units 1e-12, id)',min(results))
if __name__=='__main__':
    data=build()
    if '--record' in sys.argv:(folder/'cover.json').write_text(json.dumps(data,indent=1)+'\n')
    assert data==json.loads((folder/'cover.json').read_text())
    print('PASS cover with',len(list(slabs(data))),'exterior slabs and one local box')
    if '--trials' in sys.argv:check_trials(data)
