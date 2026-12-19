"""Recheck the 3,503 remaining whole-graph tests against all saved trees.
Requires the verified first-pass .left lists and the analytical interval bounds.
"""
from pathlib import Path
import csv, ctypes as ct, gzip, hashlib, itertools, json, os, sys, tempfile
import multiprocessing as mp
import subprocess
from fractions import Fraction as Q
if not __debug__ or sys.byteorder!='little': raise RuntimeError('Assertions and little endian required.')
ROOT=Path(os.environ.get('STUDY',Path(__file__).resolve().parents[2])).resolve()
sys.path.insert(0,str(ROOT/'zonal'))
import table
n=18
pairs=list(itertools.combinations(range(n),2))
U=Q(120084467448,10**9)
ranks=bytes([9,3,4,3,2,4])
def read_graph(key):
    assert len(key)==27 and key[0]==81 and all(63<=x<=126 for x in key[1:]) and ((key[-1]-63)&7)==0
    g=[set() for _ in range(n)]
    k=0
    for j in range(1,n):
        for i in range(j):
            if (key[1+k//6]-63)>>(5-k%6)&1:g[i].add(j);g[j].add(i)
            k+=1
    assert all(4<=len(s)<=6 for s in g)
    return g

def interval(kind,edge,c,diag):
    a=Q(37,100);b=Q(93,125)
    assert c<=6 and (not edge or c<=2)
    if kind=='transfer':
        if edge:return (a if c else Q(56,100)),b
        if not c:return Q(-1),Q(-8,100)
        return 2*c*a*a/(1+(c-1)*b)-1,a
    assert kind in ('plain','strong')
    if edge:return [Q(60,100),Q(45,100),a][c],b
    if not c:return Q(-1),Q(-18,100)
    hi=Q(25,100) if c==1 else (a if diag else Q(36 if kind=='plain' else 35,100))
    return 2*c*a*a/(1+(c-1)*b)-1,hi
def setup(where):
    global kernel,coeff,rows,types
    types=sorted(set(interval(kind,e,c,diag) for kind in ('transfer','plain','strong')
              for e in range(2) for c in range(3 if e else 7) for diag in range(2)))
    assert len(types)<256
    m,rows=table.table(6,5,types)
    assert rows==448
    coeff=(ct.c_int64*len(m))(*(m[(i*rows+j)*7+k] for i in range(len(types)) for k in range(7) for j in range(rows)))
    obj=Path(where)/'bound.so'
    subprocess.run([os.environ.get('CXX','g++'),'-O3','-march=native','-std=c++20','-fPIC','-shared',
                   str(ROOT/'N18/alternatives/check18.cpp'),'-o',str(obj)],check=True)
    kernel=ct.CDLL(str(obj.resolve())).check_bound
    kernel.argtypes=[ct.c_int]*3+[ct.POINTER(ct.c_int64)]+[ct.c_char_p]*4
    kernel.restype=ct.c_int64
def slots_for(key,kind):
    g=read_graph(key)
    q=[{j for j in g[i] if len(g[i]&g[j])<=1} for i in range(n)]
    return bytes(types.index(interval(kind,j in g[i],len(g[i]&g[j]),len(q[i]&q[j])>=2)) for i,j in pairs)
def tree(raw,slots):
    cuts=bytearray([0,32]*153)
    def visit():
        i=raw.read(1)[0]
        if i==255:
            payload=raw.read(900)
            assert len(payload)==900
            z=kernel(6,rows,len(types),coeff,slots,ranks,payload,bytes(cuts))
            assert z*10**9>120084467448*(1<<42),z
            return 1,z
        assert i<153
        j=raw.read(1)[0];a,b=cuts[2*i:2*i+2]
        assert a<j<b
        cuts[2*i+1]=j
        count,minimum=visit()
        cuts[2*i]=j;cuts[2*i+1]=b
        t,v=visit()
        cuts[2*i]=a
        return count+t,min(minimum,v)
    out=visit()
    assert cuts==bytearray([0,32]*153)
    return out
def one(job):
    path,kind=job
    entries=[]
    with gzip.open(path,'rb') as raw:
        while key:=raw.read(27):
            cnt,z=tree(raw,slots_for(key,kind))
            entries.append((key,cnt,z))
    return entries
def digest(key):return hashlib.sha256(key).hexdigest()[:16]
def replay(where,workers):
    folder=Path(where);hist=folder/'hist'
    left=[key for d in range(6) for key in (ROOT/f'zonal/hist/18-37-d{d}.left').read_bytes().splitlines()]
    assert len(left)==len(set(left))==3503
    expected=set(left)
    changed={};by_id={digest(key):key for key in left}
    assert len(by_id)==len(left)
    for row in (ROOT/'zonal/tri-transfer.log').read_text().splitlines()[1:]:
        new,old,state,orig,*idx=row.split()
        if state!='tree':continue
        k=orig.encode('ascii');t=by_id[new]
        p=list(map(int,idx));assert sorted(p)==list(range(n)) and digest(k)==old
        g,h=read_graph(t),read_graph(k)
        assert all((j in g[i])==(p[j] in h[p[i]]) for i,j in pairs)
        assert k not in changed
        changed[k]=t
    assert len(changed)==4
    tasks=[]
    for level in ('cuts','deep','last'):
        tasks+=[(hist/f'18-37-d{d}.{level}.gz','plain') for d in range(6)]
    tasks.extend((folder/'full'/f'18_{digest(k)}.tree.gz','transfer') for k in changed)
    tasks.extend((path,'strong') for path in sorted(hist.glob('*.ref.gz')))
    assert len(tasks)==53
    count=0;least=1<<62
    with tempfile.TemporaryDirectory(dir=os.environ.get('SCRATCH')) as tmp:
        setup(tmp)
        with mp.get_context('fork').Pool(workers) as pool:
            for (path,kind),ar in zip(tasks,pool.imap(one,tasks,chunksize=1),strict=True):
                if kind!='plain':assert len(ar)==1
                for k,leaves,z in ar:
                    key=changed[k] if kind=='transfer' else k
                    assert key in expected
                    expected.remove(key)
                    count+=leaves;least=min(least,z)
                print(path.name,len(ar),sum(x[1] for x in ar),len(expected),flush=True)
    assert len(expected)==70 and count==237893
    rows=list(csv.DictReader((ROOT/'zonal/n18-queue.csv').open(newline='')))
    data=json.loads((ROOT/'N18/domains.json').read_text())
    assert len(rows)==len(data['cases'])==70
    assert {q['graph6'].encode() for q in rows}==expected
    for row in rows:
        k=row['graph6'].encode('ascii')
        assert row['id']==digest(k)
        assert data['cases'][row['id']]['key']==row['graph6']
    print('PASS 3503 minus 3433 equals 70. Verified',count,'leaves. Minimum margin',Q(least,1<<42)-U)
if __name__=='__main__':replay(sys.argv[1],int(sys.argv[2]))
