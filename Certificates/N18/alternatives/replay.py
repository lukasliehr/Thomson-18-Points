"""Stand-alone N18 graph tree audit. Only table.py is needed from zonal/."""
import argparse, csv, ctypes as ct, gzip, hashlib, json, multiprocessing as mp, os, sys
from pathlib import Path
from itertools import combinations
from fractions import Fraction as Q
if not __debug__ or sys.byteorder!='little':
    raise RuntimeError('Assertions and little-endian 16-bit binary data are required.')
here=Path(__file__).resolve().parent
src=Path(os.environ.get("SRC",here.parent.parent)).resolve()
sys.path.insert(0,str(src/'zonal'))
import table
n=18
pairs=list(combinations(range(n),2))
ranks=bytes((9,3,4,3,2,4))
U=Q(120084467448,10**9)
threshold=(U*(1<<42))//1
scale=10**9
a,b=Q(37,100),Q(744,1000)
def interval(edge,c,diag):
    if edge:
        assert c<=2
        return ([Q(60,100),Q(45,100),a][c],b)
    if c==0:return Q(-1),Q(-18,100)
    return 2*c*a*a/(1+(c-1)*b)-1,(Q(25,100) if c==1 else a if diag else Q(35,100))
types=sorted(set([interval(True,c,False) for c in range(3)]+
                 [interval(False,c,d) for c in range(7) for d in [True,False]]))
def labels(row,case):
    key=row['graph6']
    assert len(key)==27 and key[0]=='Q' and key==case['key']
    assert hashlib.sha256(key.encode('ascii')).hexdigest()[:16]==row['id']
    assert all(63<=ord(x)<=126 for x in key[1:])
    bits=''.join(format(ord(x)-63,'06b') for x in key[1:])
    assert len(bits)==156 and bits[153:]=='000'
    g=[set() for _ in range(n)]
    for bit,(i,j) in zip(bits,((i,j) for j in range(1,n) for i in range(j))):
        if bit=='1':
            g[i].add(j);g[j].add(i)
    assert sum(map(len,g))==2*(48-int(row['deficit'])) and all(4<=len(t)<=6 for t in g)
    q=[{j for j in g[i] if len(g[i]&g[j])<=1} for i in range(n)]
    intervals={(i,j):interval(j in g[i],len(g[i]&g[j]),len(q[i]&q[j])>=2) for i,j in pairs}
    # domains.json has integer lower endpoints rounded down. Use the actual
    # rational common-neighbor inequality, then check those reference labels.
    perm=case['permutation']
    assert sorted(perm)==list(range(n))
    box=[]
    for i,j in pairs:
        lo,hi=intervals[tuple(sorted((perm[i],perm[j])))]
        box.append([(scale*lo)//1,(scale*hi)//1])
    assert box==case['box']
    return bytes(types.index(intervals[p]) for p in pairs)
def setup():
    global checker,coeff,rows
    data,rows=table.table(6,5,types)
    assert rows==448 and len(data)==len(types)*rows*7
    coeff=(ct.c_int64*len(data))(*(data[(i*rows+r)*7+k] for i in range(len(types))
                                      for k in range(7) for r in range(rows)))
    checker=ct.CDLL(str(Path(os.environ.get('CHECK18',here/'check18.so')).resolve())).check_bound
    checker.argtypes=[ct.c_int]*3+[ct.POINTER(ct.c_int64)]+[ct.c_char_p]*4
    checker.restype=ct.c_int64
def audit(item):
    row,case,archive,slots=item
    path=args.evidence/archive
    key=row['graph6'].encode('ascii')
    raw_hash=hashlib.sha256(key)
    splits=bytearray(key)
    worst=1<<62;leaves=maxdepth=0
    cuts=bytearray([0,32]*len(pairs))
    def visit(d):
        nonlocal worst,leaves,maxdepth
        i=raw.read(1)[0]
        splits.append(i)
        raw_hash.update(bytes([i]))
        if i==255:
            packed=raw.read(36*sum(ranks))
            assert len(packed)==900
            raw_hash.update(packed)
            z=checker(6,rows,len(types),coeff,slots,ranks,packed,bytes(cuts))
            assert z>threshold,(row['id'],leaves,z,threshold)
            leaves+=1;worst=min(worst,z);maxdepth=max(maxdepth,d)
            return
        assert i<len(pairs)
        h=raw.read(1)[0];splits.append(h)
        raw_hash.update(bytes([h]))
        lo,hi=cuts[2*i:2*i+2]
        assert lo<h<hi
        cuts[2*i+1]=h
        visit(d+1)
        cuts[2*i:2*i+2]=bytes([h,hi])
        visit(d+1)
        cuts[2*i]=lo
    with gzip.open(path,'rb') as raw:
        assert raw.read(len(key))==key
        visit(0)
        assert not raw.read(1)
    assert cuts==bytearray([0,32]*len(pairs)) and len(splits)==len(key)+3*leaves-2
    with path.open('rb') as f:sha=hashlib.file_digest(f,'sha256').hexdigest()
    tree=args.report/'splits'/(row['id']+'.gz')
    if args.record:
        tree.write_bytes(gzip.compress(splits,compresslevel=5,mtime=0))
    else:
        assert gzip.decompress(tree.read_bytes())==splits
    return dict(id=row['id'],graph6=row['graph6'],family=case['family'],archive=archive,leaves=leaves,
                depth=maxdepth,bound42=worst,sha256=sha,raw_sha256=raw_hash.hexdigest(),split_sha256=hashlib.sha256(splits).hexdigest())
def inputs():
    data=json.loads((src/'N18/domains.json').read_text())
    assert data['unit']==scale and data['pairs']==[list(p) for p in pairs]
    with (src/'zonal/n18-queue.csv').open(newline='') as f:rows=list(csv.DictReader(f))
    assert len(rows)==len(set(r['graph6'] for r in rows))==70
    assert {r['id'] for r in rows}==data['cases'].keys()
    assert [r['id'] for r in rows if r['candidate']=='1']==[data['candidate']]==['53584c2eb9183d90']
    return rows,data
def audit_all():
    rows,data=inputs()
    manifest=args.report/'trees.csv'
    if args.record:
        (args.report/'splits').mkdir(exist_ok=True,parents=True)
        files={}
        for directory in ['baseline','fast','stream','extra']:
            for p in (args.evidence/directory).glob('*.gz'):
                if p.stem not in files:files[p.stem]=str(p.relative_to(args.evidence))
    else:
        with manifest.open(newline='') as f:packed=list(csv.DictReader(f))
        files={r['id']:r['archive'] for r in packed}
        assert len(files)==len(packed)
    assert set(files)<=(set(data['cases'])-{data['candidate']})
    if args.skip_deletions:
        files={k:v for k,v in files.items() if data['cases'][k]['family']!='deletion'}
    if args.subset:
        names=set()
        for prefix in args.subset.split(','):
            k,=[k for k in files if k.startswith(prefix)]
            names.add(k)
        files={k:files[k] for k in names}
    if not args.record:
        packed=[r for r in packed if r['id'] in files]
    tasks=[]
    for r in rows:
        k=r['id'];case=data['cases'][k]
        slots=labels(r,case)
        if k in files:tasks.append((r,case,files[k],slots))
    setup()
    results=[]
    with mp.get_context('fork').Pool(args.workers) as pool:
        for record in pool.imap_unordered(audit,tasks):
            print(record['id'],record['leaves'],record['depth'],record['bound42'],flush=True)
            results.append(record)
    assert len(results)==len(files)>0
    results.sort(key=lambda t:t['id'])
    if args.record:
        with manifest.open('w',newline='') as f:
            w=csv.DictWriter(f,fieldnames=results[0].keys(),lineterminator='\n');w.writeheader()
            w.writerows(results)
    else:
        ignored={'sha256'} if args.recompressed else set()
        for observed,expected in zip(results,packed,strict=True):
            assert observed.keys()==expected.keys()
            assert all(str(observed[k])==expected[k] for k in observed if k not in ignored)
    print('strict minimum lower margin',Q(min(x['bound42'] for x in results),1<<42)-U)
    print('PASS',len(results),'alternatives,',sum(x['leaves'] for x in results),'leaves')
    print('cases outside this tree collection',sorted(set(data['cases'])-set(files)-{data['candidate']}))
if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--record',action='store_true',help='Generate manifest from an archive of original trees.')
    parser.add_argument('--skip-deletions',action='store_true',help='Omit deletion-only cases covered independently.')
    parser.add_argument('--subset',help='Only replay these comma-separated unique ID prefixes.')
    parser.add_argument('--recompressed',action='store_true',help='Allow a different gzip wrapper, requiring identical uncompressed bytes.')
    parser.add_argument('--workers',type=int,default=1)
    parser.add_argument('--evidence',type=Path,default=here)
    parser.add_argument('--report',type=Path,default=here)
    args=parser.parse_args()
    assert not (args.record and (args.skip_deletions or args.subset or args.recompressed))
    audit_all()

