"""Recreate integer factors from the compact split descriptions.

This optional numerical step can depend on hardware and compiler. A build
differing from the original must still pass every integer leaf test. The
original archive on the calculation host needs no numerical regeneration.
"""
import argparse, csv, ctypes as ct, gzip, hashlib, multiprocessing as mp, os, sys
from pathlib import Path
import numpy as np
import replay as proof

HERE=Path(__file__).resolve().parent
def optimizer(libname):
    fun=ct.CDLL(str(args.libraries/libname)).minimize
    fun.restype=ct.c_double
    fun.argtypes=[ct.c_void_p,ct.c_void_p,ct.c_int,ct.c_int,ct.c_int,ct.c_double,ct.c_int]
    return fun

def regenerate(job):
    row,record,slots=job
    ident=row['id'];key=row['graph6'].encode()
    tree=gzip.decompress((args.report/'splits'/(ident+'.gz')).read_bytes())
    assert tree.startswith(key) and hashlib.sha256(tree).hexdigest()==record['split_sha256']
    archive=Path(record['archive'])
    assert archive.parent.name in {'baseline','fast','stream'}
    old=archive.parent.name=='baseline'
    polish=archive.parent.name=='stream'
    proposal=optimizer('lib18_6_quick.so' if old else 'simd.so')
    refine=optimizer('fine.so') if polish else None
    ids=np.frombuffer(slots,'u1')
    base=np.array([(proof.table.chord(hi),proof.table.chord(lo)+1) for lo,hi in proof.types],float)[ids]/1.e9
    lo=base[:,0];gap=(base[:,1]-lo)/32
    cuts=np.tile(np.array([0,32],'u1'),(len(ids),1))
    cursor=len(key);leaves=0
    worst=1<<62
    raw=hashlib.sha256()
    def emit(buf):
        raw.update(buf);out.write(buf)
    def visit(parent):
        nonlocal cursor,leaves,worst
        if old:
            g=np.ascontiguousarray(1-.5*(base[:,:1]+(base[:,1:]-base[:,:1])*cuts[:,::-1]/32)**2)
        else:
            g=np.empty_like(base)
            g[:,0]=1-.5*(lo+gap*cuts[:,1])**2
            g[:,1]=1-.5*(lo+gap*cuts[:,0])**2
        if parent is None:
            v=np.empty((25,18))
            p=(130,220,210 if old else 250,.025,3)
        else:
            v=parent.copy()
            p=(15,85,110,.025,0) if old else (6,56,78,.025,0)
        score=proposal(g.ctypes.data,v.ctypes.data,*p)
        i=tree[cursor];cursor+=1
        if i==255:
            # At either a baseline or a fast leaf the original solver stopped
            # here. The stream variant also tries a more accurate grid.
            for attempt in range(2 if polish else 1):
                if attempt:
                    score=refine(g.ctypes.data,v.ctypes.data,0,0,60,.025,0)
                if score<=0:continue
                q=np.rint(v*32768)
                if not(np.all(q<32768) and np.all(q>=-32768)):continue
                buf=q.astype('<i2').tobytes()
                bound=proof.checker(6,proof.rows,len(proof.types),proof.coeff,slots,proof.ranks,buf,cuts.tobytes())
                if bound>proof.threshold:
                    emit(b'\xff'+buf);leaves+=1;worst=min(worst,bound)
                    return
            raise RuntimeError(f'{ident} leaf {leaves} failed regeneration')
        assert i<len(slots)
        # A failed stream leaf with nonnegative sampled score was refined
        # before subdividing. Its children inherit those modified factors.
        if polish and score>=0:refine(g.ctypes.data,v.ctypes.data,0,0,60,.025,0)
        j=tree[cursor];cursor+=1
        emit(bytes([i,j]))
        a,b=cuts[i].copy()
        assert a<j<b
        cuts[i,1]=j
        visit(v)
        cuts[i,0]=j;cuts[i,1]=b
        visit(v)
        cuts[i,0]=a
    path=args.output/archive
    path.parent.mkdir(parents=True,exist_ok=True)
    if path.exists():raise FileExistsError(path)
    with gzip.open(path.with_suffix('.tmp'),'wb',compresslevel=2) as out:
        emit(key)
        visit(None)
    assert cursor==len(tree) and leaves==int(record['leaves'])
    assert raw.hexdigest()==record['raw_sha256'],f'{ident}: regenerated factors differ'
    assert worst==int(record['bound42'])
    path.with_suffix('.tmp').rename(path)
    return ident,leaves,worst,raw.hexdigest()
def main():
    rows,domains=proof.inputs()
    by_id={r['id']:r for r in rows}
    jobs=[]
    with (args.report/'trees.csv').open(newline='') as f:records=list(csv.DictReader(f))
    if args.skip_deletions:records=[r for r in records if r['family']!='deletion']
    if args.subset:
        names=set()
        for prefix in args.subset.split(','):
            k,=[r['id'] for r in records if r['id'].startswith(prefix)]
            names.add(k)
        records=[r for r in records if r['id'] in names]
    for r in records:
        row=by_id[r['id']]
        assert row['candidate']=='0' and r['graph6']==row['graph6']
        jobs.append((row,r,proof.labels(row,domains['cases'][r['id']])))
    # Dispatch the longest runs first to avoid a tail of idle workers.
    jobs.sort(key=lambda t: -int(t[1]['leaves'])*(3 if t[1]['archive'].startswith('baseline/') else 1))
    os.environ['CHECK18']=str(args.libraries/'check18.so')
    proof.setup()
    with mp.get_context('fork').Pool(args.workers) as pool:
        for record in pool.imap_unordered(regenerate,jobs):print(*record,flush=True)
if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--report',type=Path,default=HERE)
    parser.add_argument('--output',type=Path,required=True)
    parser.add_argument('--libraries',type=Path,default=HERE)
    parser.add_argument('--workers',type=int,default=1)
    parser.add_argument('--skip-deletions',action='store_true')
    parser.add_argument('--subset')
    args=parser.parse_args()
    main()

