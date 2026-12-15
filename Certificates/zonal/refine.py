"""One more exact pass on named alternatives with the asymmetric .35/.37 crossing rule."""
from histreplay import *
import cut, csv
def narrower(n,th):
    intervals=boxes(n,th)
    for k in range(5,10):
        intervals[k]=(intervals[k][0],Q('.35'))
    return intervals
def solve(row):
    key=row['graph6'].encode()
    assert hashlib.sha256(key).hexdigest()[:16]==row['id']
    path=HI/(row['id']+'.ref.gz')
    if sys.argv[2]=='run':
        _,tree,total,nleaf,b,seconds=cut.attempt((18,37,key,6))
        if tree is None: return row,False,total,0,1.,seconds
        with gzip.open(path,'wb',compresslevel=2) as f:f.write(key+tree)
    elif not path.exists():
        return row,False,0,0,1.,0.
    with gzip.open(path,'rb') as f:
        assert f.read(len(key))==key
        leaves,margin=cut.verify(18,37,6,key,f)
        assert not f.read(1)
    return row,True,2*leaves-1,leaves,float(margin),0.
if __name__=='__main__':
    cut.slots_for=slots_for
    cut.domains=narrower
    cut.kernel(18,37,6)
    with open('n18-open.csv',newline='') as f:
        reader=csv.DictReader(f); rows=list(reader)
    keep=[r for r in rows if r['candidate']=='1']
    assert len(keep)==1
    jobs=[r for r in rows if r['candidate']=='0']
    solved=total=0
    start=time.monotonic()
    with mp.Pool(int(sys.argv[1])) as pool:
        for row,ok,nodes,count,b,t in pool.imap_unordered(solve,jobs):
            total+=count
            solved+=int(ok)
            if not ok:keep.append(row)
            print(row['id'],int(ok),nodes,count,f'{b:.9g}',round(time.monotonic()-start,1),flush=True)
    with open('n18-refined.csv','w',newline='') as f:
        writer=csv.DictWriter(f,fieldnames=reader.fieldnames)
        writer.writeheader()
        writer.writerows(sorted(keep,key=lambda r:(-int(r['candidate']),int(r['deficit']),r['id'])))
    print('solved',solved,'leaves',total,'left',len(keep),'by_deficit',*[sum(int(r['deficit'])==d for r in keep) for d in range(6)])
