"""Numerical search + exact arithmetic checks for selected individual graphs.
Adapted from N16 Certificates/Reference/smaller/zonal/{split,certify}.py.
"""
from pilot import *
import table
from fractions import Fraction as Q
import ctypes as ct
import gzip
DEPTH=6
STEPS=1<<DEPTH
width=1
U0={16:Q('92.911655303'),17:Q('106.050404829'),18:Q('120.084467448')}
def matrix(V):
    return np.add.reduceat(V[:,I]*V[:,J],np.cumsum([0]+list(RANKS))[:-1],axis=0).T

def weighted_choice(g, V, cuts, base):
    n = 40
    T = np.linspace(*g.T, n).T
    P = legvander(T, len(RANKS))[:, :, 1:]
    coef = matrix(V)
    vals = (2 - 2 * T) ** -0.5 - 2 * (P * coef[:, None, :]).sum(axis=2)
    # approximate the distribution over competing wells by softmax
    p = np.exp(-np.maximum(0, (vals - vals.min(axis=1)[:, None]) - 0.000007) / 0.000018)
    p /= p.sum(axis=1)[:, None]
    m = (T * p).sum(axis=1)
    partial = np.cumsum(p, axis=1)
    delta = np.cumsum((m[:, None] - T) * p, axis=1)
    score = delta**2 / np.maximum(0.05, partial * (1 - partial))
    # Extra weight for a branch well away from the support.
    score *= 1 + np.minimum(0.75, (vals - vals.min(axis=1)[:, None]) * 1800)
    score *= np.maximum(0.25, m + 1)[:, None] ** 1.25
    score[cuts[:, 1] - cuts[:, 0] < 2] = 0
    score[:, -1] = 0
    if np.max(score) < 1e-8:
        return None
    ids = score.argmax(axis=1)
    group = score.max(axis=1)
    zz = np.argsort(-group)
    best = -1.0e6
    sel = None
    for i in zz[:width]:
        k = ids[i]
        p0 = partial[i, k]
        if p0 < 0.00001 or p0 > 0.99999:
            continue
        H = m[i] + 0.5 * delta[i, k] * (1 / (1 - p0) - 1 / p0)
        r0, r1 = base[i]
        cut = int(round((np.sqrt(2 - 2 * H) - r0) * STEPS / (r1 - r0)))
        cut = min(int(cuts[i, 1]) - 1, max(int(cuts[i, 0]) + 1, cut))
        threshold = 1 - 0.5 * (r0 + (r1 - r0) * cut / STEPS) ** 2
        if width == 1:
            return int(i), cut, partial[i, ids[i]] > 0.5
        pred = []
        for side in range(2):
            h = g.copy()
            h[i, side] = threshold
            f = V.copy()
            pred.append(fast(h.ctypes.data, f.ctypes.data, 0, 17, 0, 0.025, 0))
        v = 0.80 * min(pred) + 0.20 * max(pred)
        if v > best:
            best = v
            sel = int(i), cut, pred[0] > pred[1]
    return sel


def setup(n,edit,d,params=None):
    global fast,RANKS,I,J
    t,b,gap=PARAMS[n] if params is None else params
    a,bounds,g,(I,J),U=graph(n,t,b,gap,edit)
    lib=ct.CDLL(f'./lib{n}_{d}_stable.so')
    fast=lib.minimize
    fast.restype=ct.c_double
    fast.argtypes=[ct.c_void_p,ct.c_void_p,ct.c_int,ct.c_int,ct.c_int,ct.c_double,ct.c_int]
    check=lib.check_bound
    check.argtypes=[ct.c_int,ct.c_int,ct.c_int,ct.POINTER(ct.c_int64),ct.c_char_p,ct.c_char_p,ct.c_char_p,ct.c_char_p]
    check.restype=ct.c_int64
    RANKS=bytes([9,3,4,3,2,4][:d])
    t,b,gap=map(lambda x:Q(str(x)),(t,b,gap))
    big=max(t,Q(str({(17,.37):.5,(18,.37):.56,(17,.39):.47,(17,.4):.45,(18,.35):.58}.get((n,float(t)),{16:.5,17:.53,18:.55}[n]))))
    def interval(edge,m):
        if edge: return (t if m or gap>=t else big,b)
        return (2*m*t*t/(1+(m-1)*b)-1,t) if m else (Q(-1),gap)
    pair=[interval(int(edge),int(m)) for edge,m in zip(a[I,J],(a@a)[I,J])]
    assert np.max(np.abs(np.array(pair,float)-bounds))<1e-12
    types=sorted(set(pair))
    slots=bytes(types.index(x) for x in pair)
    grid=np.array([(table.chord(hi),table.chord(lo)+1) for lo,hi in types],float)/1.e9
    base=grid[np.frombuffer(slots,dtype='u1')]
    coeff,rows=table.table(d,DEPTH,types)
    def verifier(buf,cuts):
        assert len(buf)==2*sum(RANKS)*n
        assert cuts.shape==(n*(n-1)//2,2) and cuts.dtype==np.uint8
        return Q(check(d,rows,len(types),coeff,slots,RANKS,buf,cuts.tobytes()),1<<42)
    return verifier,base,a

def run_tree(task):
    n,edit,d,budget,params=task
    start=time.monotonic()
    verifier,base,a=setup(n,edit,d,params)
    total=leaves=deepest=0
    worst=Q(1000)
    root=None
    mindepth=1000
    def visit(cuts,V,depth):
        nonlocal total,leaves,deepest,worst,root,mindepth
        if total>=budget: return None
        total+=1
        deepest=max(deepest,depth)
        g=np.ascontiguousarray(1-.5*(base[:,:1]+(base[:,1:]-base[:,:1])*cuts[:,::-1]/STEPS)**2)
        if V is None:
            V=np.empty((sum(RANKS),n))
            score=fast(g.ctypes.data,V.ctypes.data,130,220,210,.025,3)
            root=score
        else:
            V=V.copy()
            score=fast(g.ctypes.data,V.ctypes.data,15,85,110,.025,0)
        if score>0:
            q=np.rint(V*32768)
            if np.all(q<32768) and np.all(q>=-32768):
                buf=q.astype('<i2').tobytes()
                bound=verifier(buf,cuts)
                if bound>U0[n]:
                    worst=min(worst,bound)
                    leaves+=1
                    return b'\xff'+buf
        if total%500==0 or depth>=240:
            print('progress',n,edit,d,total,leaves,deepest,depth,round(score,7),round(time.monotonic()-start,2),flush=True)
        if depth>=240: return None
        choice=weighted_choice(g,V,cuts,base)
        if choice is None: return None
        i,j,flip=choice
        sons=[None,None]
        for side in ([1,0] if flip else [0,1]):
            sub=cuts.copy()
            sub[i,1-side]=j
            sons[side]=visit(sub,V,depth+1)
            if sons[side] is None: return None
        return bytes([i,j])+sons[0]+sons[1]
    result=visit(np.tile(np.array([0,STEPS],dtype='u1'),(len(I),1)),None,0)
    if result:
        with gzip.open(f'tree_{n}_{edit}_{d}_{params[0] if params else PARAMS[n][0]}.gz','wb',compresslevel=2) as f: f.write(result)
    return ' '.join(map(str,['finish',n,edit,d,bool(result),total,leaves,deepest,round(root,6),
                         float(worst-U0[n]),round(time.monotonic()-start,3)]))

if __name__=='__main__':
    items=[(16,.47254,5),(17,.30902,5),(18,.45582,5),(17,.30902,6),(18,.45582,6),(17,.25688,5),(17,.56576,5)]
    jobs=[(n,e,d,int(sys.argv[1]),None) for n,e,d in items]
    with mp.Pool(6) as pool:
        for msg in pool.imap_unordered(run_tree,jobs):
            print(msg,flush=True)
