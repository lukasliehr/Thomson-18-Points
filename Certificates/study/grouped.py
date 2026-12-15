"""Re-encode the remaining N18 graphs and verify a cover of the edited graphs
by two marked domains. The separate energy certificates use these domains."""
from pathlib import Path
from itertools import combinations
from fractions import Fraction as Q
import hashlib,csv,sys,json
if not __debug__:raise RuntimeError('Assertions must be enabled')
n=18
p=[0,13,4,10,2,5,7,8,6,15,14,1,9,3,16,11,12,17]
edits=[((0,6),(1,15)),((0,17),(1,3)),((2,5),(8,16)),((2,9),(7,16)),
       ((5,10),(11,16)),((6,12),(1,14)),((12,17),(1,13)),((9,10),(4,16))]
pairs=list(combinations(range(n),2))
def decode(row):
    key=row['graph6']
    assert len(key)==27 and key[0]=='Q'
    assert hashlib.sha256(key.encode()).hexdigest()[:16]==row['id']
    bits=''.join(format(ord(x)-63,'06b') for x in key[1:])
    assert len(bits)==156 and bits[153:]=='000'
    g=[[0]*n for _ in range(n)]
    for bit,(i,j) in zip(bits,((i,j) for j in range(1,n) for i in range(j))):g[i][j]=g[j][i]=int(bit)
    assert sum(map(sum,g))==2*(48-int(row['deficit']))
    return g
def relabel(g,t):
    assert sorted(t)==list(range(n))
    return [[g[i][j] for j in t] for i in t]
def box(g):
    # outward endpoints in 10^-9. A nonedge >=.35 would have to be a diagonal
    # of a quadrilateral face by the mixed crossing certificate.
    c=[[sum(x*y for x,y in zip(u,v)) for u in g] for v in g]
    q=[[int(g[i][j] and c[i][j]<=1) for i in range(n)] for j in range(n)]
    ans=[]
    for i,j in pairs:
        m=c[i][j]
        if g[i][j]:
            assert m<=2
            ans.append([[600,450,370][m]*1000000,744000000])
        else:
            may_quad=sum(x*y for x,y in zip(q[i],q[j]))>=2
            hi=-180 if m==0 else 250 if m==1 else 370 if may_quad else 350
            lo=-10**9 if not m else (10**9*(2*m*Q(37,100)**2/(1+(m-1)*Q(744,1000))-1))//1
            ans.append([lo,hi*1000000])
    return ans
def generate(path):
    final=list(csv.DictReader(path.open(newline='')))
    marked={x['id']:x for x in csv.DictReader(path.with_suffix('.edits.csv').open(newline=''))}
    meta=json.loads(Path('N18/graph.json').read_text())
    A=meta['adjacency']; autos=meta['automorphisms']
    assert set(e for e,f in edits)=={tuple(e) for e in meta['pair_orbits'][13]['entries']}
    for (i,j),(a,b) in edits:
        assert A[i][j] and not A[a][b]
        assert [k for k in range(n) if A[i][k] and A[j][k]]==[a,b]
        assert all(A[s][t] and tuple(sorted((s,t))) not in [e for e,f in edits] for s in (i,j) for t in (a,b))
    assert {tuple(sorted((r[0],r[6]))) for r in autos}=={e for e,f in edits}
    cases={};groups={}; labels=[]
    for row in final:
        key=row['id'];g=decode(row)
        assert key not in cases
        case=dict(key=row['graph6'],permutation=list(range(n)),family='other')
        if key in marked:
            data=marked[key];status=data['status']
            assert len(status)==8 and set(status)<=set('KDX')
            b=[r[:] for r in A]
            for ch,(e,f) in zip(status,edits):
                i,j=e;a,v=f
                b[i][j]=b[j][i]=int(ch=='K')
                b[a][v]=b[v][a]=int(ch=='X')
            s=list(map(int,data['permutation'].split()))
            t=[s[i] for i in p]
            assert relabel(g,t)==b
            if status=='K'*8:
                kind='candidate';labels.append(key)
            else:
                kind='flip' if 'X' in status else 'deletion'
                target=edits[status.index('X' if kind=='flip' else 'D')][0]
                r=next(r for r in autos if tuple(sorted((r[0],r[6])))==target)
                t=[t[i] for i in r]
            case.update(family=kind,permutation=t)
            g=relabel(g,t)
        assert int(row['candidate'])==int(case['family']=='candidate')
        case['box']=box(g)
        cases[key]=case
    assert len(labels)==1 and set(marked)<=set(cases)
    for kind in ('flip','deletion'):
        ids=[h for h,c in cases.items() if c['family']==kind]
        if not ids:continue
        hull=[[min(cases[h]['box'][i][0] for h in ids),max(cases[h]['box'][i][1] for h in ids)] for i in range(len(pairs))]
        assert hull[pairs.index((0,6))][1]<=(350000000 if kind=='flip' else 370000000)
        assert (hull[pairs.index((1,15))][0]>=370000000 if kind=='flip' else hull[pairs.index((1,15))][1]<=370000000)
        groups[kind]=dict(ids=ids,box=hull)
    return dict(unit=10**9,pairs=[list(p) for p in pairs],candidate=labels[0],groups=groups,cases=cases)
if __name__=='__main__':
    data=generate(Path('zonal/n18-refined.csv'))
    target=Path('N18/domains.json')
    if '--record' in sys.argv: target.write_text(json.dumps(data,separators=(',',':'))+'\n')
    assert data==json.loads(target.read_text())
    for k in ('candidate','flip','deletion','other'):
        print(k,sum(c['family']==k for c in data['cases'].values()))
    print('PASS cover and relabeling of',len(data['cases']),'keys, unique candidate',data['candidate'])
