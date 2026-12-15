"""Small-budget binary subdivision of unresolved graph-specific energy boxes."""
from census_test import *
import branch
import io
branch.DEPTH=5
branch.STEPS=1<<branch.DEPTH
LIMIT=int(os.environ.get('LIMIT',31))
DEEP=LIMIT>31
LAST=os.environ.get('LAST')=='1'
SRC='.after' if LAST else '.remaining' if DEEP else '.left'
TREE='.last.gz' if LAST else '.deep.gz' if DEEP else '.cuts.gz'
DST='.last' if LAST else '.after' if DEEP else '.remaining'
@lru_cache(None)
def kernel(n,th,d):
    tag=os.environ.get('SEARCH_LIB','stable')
    lib=ct.CDLL(f'./lib{n}_{d}_{tag}.so')
    fast=lib.minimize
    fast.restype=ct.c_double
    fast.argtypes=[ct.c_void_p,ct.c_void_p,ct.c_int,ct.c_int,ct.c_int,ct.c_double,ct.c_int]
    check=lib.check_bound
    check.argtypes=[ct.c_int,ct.c_int,ct.c_int,ct.POINTER(ct.c_int64),ct.c_char_p,ct.c_char_p,ct.c_char_p,ct.c_char_p]
    check.restype=ct.c_int64
    ranks=bytes([9,3,4,3,2,4][:d])
    types=domains(n,th)
    grid=np.array([(table.chord(hi),table.chord(lo)+1) for lo,hi in types],float)/1.e9
    coeff,rows=table.table(d,branch.DEPTH,types)
    def verifier(buf,slots,cuts):
        assert len(buf)==2*sum(ranks)*n
        assert len(slots)==n*(n-1)//2
        assert len(cuts)==n*(n-1)
        return Q(check(d,rows,len(types),coeff,slots,ranks,buf,cuts),1<<42)
    return verifier,fast,grid,ranks
def slots_for(a,u,m):
    return np.where(a[u]>0,m==0,2+m).astype('u1')
def attempt(task):
    n,th,key,d=task
    start=time.monotonic()
    v,fast,grid,ranks=kernel(n,th,d)
    u=branch.I,branch.J=np.triu_indices(n,1)
    branch.RANKS=ranks;branch.fast=fast
    a=adj(key)
    assert len(a)==n
    m=(a@a)[u]
    ids=slots_for(a,u,m)
    slots=ids.tobytes()
    base=grid[ids]
    total=leaves=0
    worst=Q(1)
    def visit(cuts,V):
        nonlocal total,leaves,worst
        if total>=LIMIT: return None
        total+=1
        if total%10000==0: print('visited',key.decode(),total,leaves,round(time.monotonic()-start,1),flush=True)
        g=np.ascontiguousarray(1-.5*(base[:,:1]+(base[:,1:]-base[:,:1])*cuts[:,::-1]/branch.STEPS)**2)
        if V is None:
            V=np.empty((sum(ranks),n))
            score=fast(g.ctypes.data,V.ctypes.data,130,220,210,.025,3)
        else:
            V=V.copy()
            score=fast(g.ctypes.data,V.ctypes.data,15,85,110,.025,0)
        if score>0:
            q=np.rint(V*32768)
            if np.all(q<32768) and np.all(q>=-32768):
                buf=q.astype('<i2').tobytes()
                b=v(buf,slots,cuts.tobytes())
                if b>U0[n]:
                    worst=min(worst,b-U0[n]);leaves+=1
                    return b'\xff'+buf
        choice=branch.weighted_choice(g,V,cuts,base)
        if choice is None: return None
        i,j,flip=choice
        sons=[None,None]
        for side in ([1,0] if flip else [0,1]):
            sub=cuts.copy()
            sub[i,1-side]=j
            sons[side]=visit(sub,V)
            if sons[side] is None: return None
        return bytes([i,j])+sons[0]+sons[1]
    result=visit(np.tile(np.array([0,branch.STEPS],dtype='u1'),(len(ids),1)),None)
    return key,result,total,leaves,worst,time.monotonic()-start

def verify(n,th,d,key,raw):
    v,fast,grid,ranks=kernel(n,th,d)
    a=adj(key)
    assert len(a)==n and max(a.sum(axis=0))<=6
    u=np.triu_indices(n,1)
    m=(a@a)[u]
    ids=slots_for(a,u,m)
    slots=ids.tobytes()
    def parse(cuts):
        tag=raw.read(1)[0]
        if tag==255:
            b=v(raw.read(2*sum(ranks)*n),slots,cuts.tobytes())
            assert b>U0[n]
            return 1,b-U0[n]
        assert tag<len(ids)
        j=raw.read(1)[0]
        assert cuts[tag,0]<j<cuts[tag,1]
        l,r=cuts.copy(),cuts.copy()
        l[tag,1]=r[tag,0]=j
        z1,v1=parse(l);z2,v2=parse(r)
        return z1+z2,min(v1,v2)
    return parse(np.tile(np.array([0,branch.STEPS],dtype='u1'),(len(ids),1)))

def execute(workers,params,recheck):
    print('n theta missing tried resolved single leaves open nodes worst_margin seconds',flush=True)
    with mp.Pool(workers) as pool:
        for n,th in params:
            for miss in MISSES:
                d={17:5,18:6}[n]
                name=f'{OUT}/{n}-{th}-d{miss}'
                keys=Path(name+SRC).read_bytes().splitlines()
                todo=set(keys)
                assert len(todo)==len(keys)
                jobs=[(n,th,key,d) for key in keys]
                single=leaves=nodes=0
                worst=Q(1)
                cpu=0.
                if recheck:
                    with gzip.open(name+TREE,'rb') as f:
                        while key:=f.read(len(keys[0]) if keys else 1):
                            assert key in todo
                            todo.remove(key)
                            count,margin=verify(n,th,d,key,f)
                            worst=min(worst,margin)
                            leaves+=count
                            single+=int(count==1)
                    unresolved=Path(name+DST).read_bytes().splitlines()
                    assert len(unresolved)==len(todo) and set(unresolved)==todo
                else:
                    with gzip.open(name+TREE,'wb',compresslevel=2) as certs,open(name+DST,'wb') as left:
                        for key,tree,tot,nleaf,val,cost in pool.imap_unordered(attempt,jobs):
                            nodes+=tot;cpu+=cost
                            if tree:
                                todo.remove(key)
                                worst=min(worst,val)
                                leaves+=nleaf
                                single+=int(nleaf==1)
                                certs.write(key+tree)
                            else:
                                left.write(key+b'\n')
                print(n,th,miss,len(keys),len(keys)-len(todo),single,leaves,len(todo),nodes,f'{float(worst):.8g}',f'{cpu:.2f}',flush=True)
if __name__=='__main__':
    execute(int(sys.argv[1]),[tuple(map(int,s.split(','))) for s in sys.argv[3:]],sys.argv[2]=='replay')
