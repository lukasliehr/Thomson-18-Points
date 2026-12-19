"""The finite prerequisites of the contact-graph reduction at N=18. No solver."""
from pathlib import Path
from fractions import Fraction as Q
import itertools,json,sys,os
if not __debug__: raise RuntimeError('Assertions must be enabled')
ROOT=Path(__file__).resolve().parents[2]
os.chdir(ROOT)
def read(p):return json.loads(Path(p).read_text(),parse_float=Q)
T=Q(37,100); B=Q(93,125); U=Q(120084467448,10**9)
def prepare(target):
    # File order agrees with both hash manifests and the read order of erase.cpp.
    import hashlib,lzma
    hashes={}
    for path in ('census/18-hist.sha256','census/18-extra-hist.sha256'):
        for line in Path(path).read_text().splitlines():
            h,name=line.split()
            assert name not in hashes
            hashes[name]=h
    assert len(hashes)==12
    sizes=[[115,4265,70999,459736,1082098,674840],[0,44,3062,48475,165858,103279]]
    assert sum(map(sum,sizes))==2612771
    with lzma.open(ROOT/'N18/proof/graphs.xz','rb') as f:
        for i,prefix in enumerate(['18-hist','18-extra-hist']):
            for r,n in enumerate(sizes[i]):
                name=prefix+str(r)+'.g6'
                buf=f.read(28*n)
                assert len(buf)==28*n and hashlib.sha256(buf).hexdigest()==hashes[name]
                (target/name).write_bytes(buf)
        assert not f.read(1)
    print('PASS 12 target lists, 2612771 graph6 records')
def local_checks():
    sys.path.insert(0,str(ROOT/'study'))
    import graph,local,cover,grouped
    folder=ROOT/'N18'
    c=local.check(folder,18)
    assert 'Gram_radius=865/10000' in c
    e=c.split('E_floor_100=')[1].splitlines()[0]
    assert Q(e)+Q(1,10**100)<U
    assert e=='120.0844674474923186430879863802260987762809341873729040434494099583336579326092259505532346126945306232'
    graph.describe(18)
    assert json.loads((folder/'cover.json').read_text())==cover.build()
    d=grouped.generate(ROOT/'zonal/n18-refined.csv')
    assert json.loads((folder/'domains.json').read_text())==d
    assert len(d['cases'])==70 and d['candidate']=='53584c2eb9183d90'
    # Heights relative to the designated pole, allowing 2e-99 for displacement.
    rows=[[local.A(int(t)) for t in s.split()] for s in (folder/'reference.txt').read_text().splitlines()]
    X=local.M(local.normed(rows));G=X*X.transpose()
    # All products at the actual minimizer differ by less than 2e-99.
    # This strict separation also exposes every graph edge on the convex hull.
    adj=json.loads((folder/'graph.json').read_text())['adjacency']
    assert sum(map(sum,adj))==96 and sorted(map(sum,adj))==[4]*2+[5]*8+[6]*8
    for i,j in itertools.combinations(range(18),2):
        t=G[i,j];error=local.A('1e-98')
        if adj[i][j]:
            assert t>local.A('.4558')+error and t<local.A('.6752')-error
        else:
            assert t<local.A('.2035')-error
    assert 1+Q(4558,10000)>2*Q(6752,10000)
    print('PASS 48 exposed edges, 32 triangular facets by Euler and 3-dimensional span')
    for i in (12,14):
        h=G[1,i];den=10**90;k=(h*den).floor().unique_fmpz()
        assert h>local.A(k)/den+local.A('1e-98') and h<local.A(k+1)/den-local.A('1e-98')
        print('Height at index',i,'strictly between',k,'and',k+1,'in units of 10^-90.')
    print('PASS local solution, energy, graph, pair centers and labelled domains')
def anchors():
    sys.path.insert(0,str(ROOT/'separation'))
    import check
    os.chdir(ROOT/'separation')
    assert read('p18.json')['U']>=U and read('cert18.json')['upper'][-1][0]==B
    gap=read('gap18_370.json')
    assert [gap[x] for x in ('theta','start','end')]==[T,Q(-8,100),Q(56,100)]
    check.replay(18,'cert18.json','gap18_370.json')
def structure(exe,stage):
    import subprocess
    # Mixed crossing test, including the .37/.37 diagonal case.
    c=read('cross/N18-mixed.json')
    assert c['geometry'][:3]==[18,3500,7440] and c['a2']==3700
    assert (1+2*T)/3>B*B and (1+Q(35,100))/2>B*B
    subprocess.run([sys.executable,'-B',str(stage/'verify.py'),'cross/N18-mixed.json',str(exe)],check=True)
    for d in (3,7):
        path=f'valence/final{d}.json'
        row=read(path)
        assert row['n']==18 and row['d']==d and row['exact']==0 and 'link' not in row
        assert Q(row['theta'])==T and Q(row['cap'])==B
        subprocess.run([sys.executable,'-B','valence/check_degree.py',str(exe),path],check=True)
    sys.path.insert(0,str(ROOT/'geometry'))
    import gram
    gram.check(T,B)
    sys.path.insert(0,str(ROOT/'counts'))
    import replay
    # The following four affine bounds do not require any link hypotheses.
    from flint import fmpq as R
    n=18;a=R(37,100);b=R(93,125)
    replay.competitor(18)
    cm,ch,cv,rhs=replay.cut(exe,'dH',n,a,allow=2500)
    assert cv==0 and ch<0 and max(R(0),cm*153)+ch<rhs
    print('PASS T-2m+64 <= 0')
    cm,ch,cv,rhs=replay.cut(exe,'gm',n,a,b,allow=2300)
    assert ch==cv==0 and cm>0 and 41*cm<rhs
    cm,ch,cv,rhs=replay.cut(exe,'hv',n,a,b,allow=1000)
    assert ch==0 and cv<0 and max(R(0),cm*153)+7*cv<rhs
    cm,ch,cv,rhs=replay.cut(exe,'hvm',n,a,b,allow=2650)
    assert ch==0 and cm<0 and cv<0
    for m in range(42,49):
        allowed=[v for v in range(max(0,90-2*m),7) if cm*m+cv*v>=rhs]
        assert max(allowed)<=min(6,52-m)
    print('PASS m>=42, n4<=min(6,52-m) for the stated degree range')
    cm,ch,cv,rhs=replay.cut(exe,'widemd',n,a,b,allow=770,local=True)
    assert rhs-42*cm-6*cv>0
    print('PASS m>=43 given H=0 and the earlier premises')
if __name__=='__main__':
    mode,*args=sys.argv[1:]
    if mode=='prepare':prepare(Path(args[0]))
    elif mode=='local':local_checks()
    elif mode=='anchors':anchors()
    elif mode=='structure':structure(*map(Path,args))
    else:raise ValueError(mode)
