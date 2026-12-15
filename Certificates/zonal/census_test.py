"""One-box conditional witness test for graph6 census strata."""
import os
for v in ('OMP_NUM_THREADS','MKL_NUM_THREADS','OPENBLAS_NUM_THREADS','RAYON_NUM_THREADS'):
    os.environ[v]='1'
from pathlib import Path
import numpy as np
from fractions import Fraction as Q
import ctypes as ct
import table, gzip, time, sys, random, json, multiprocessing as mp
from functools import lru_cache

DEPTH=4
U0={16:Q('92.911655303'),17:Q('106.050404829'),18:Q('120.084467448')}
PARAMS={(16,30):('0.717','-0.15','0.50'),(17,35):('0.734','-0.10','0.53'),
        (17,39):('0.734','0.01','0.47'),(17,40):('0.734','0.035','0.45'),
        (18,39):('0.744','-0.04','0.55'),
        (18,35):('0.744','-0.12','0.58')}
PARAMS.update({(17,37):('0.734','-0.04','0.50'),(18,37):('0.744','-0.08','0.56')})
OUT=os.environ.get('OUT','sample')
FAMILY=os.environ.get('FAMILY','d')
MISSES=tuple(map(int,os.environ.get('MISSES','0,1,2').split(',')))
def domains(n,th):
    t=Q(th,100)
    b,gap,big=map(Q,PARAMS[n,th])
    assert gap<=t<=big
    return [(t,b),(max(t,big),b),(Q(-1),min(t,gap))]+[(2*m*t*t/(1+(m-1)*b)-1,t) for m in range(1,7)]
def adj(key):
    n=key[0]-63
    assert n in (16,17,18)
    p=n*(n-1)//2
    assert len(key)==1+(p+5)//6
    vals=np.frombuffer(key[1:],dtype='u1')-63
    assert np.all(vals<64)
    bits=np.unpackbits(vals[:,None],axis=1)[:,2:].reshape(-1)[:p]
    a=np.zeros((n,n),dtype='u1')
    a[np.tril_indices(n,-1)]=bits
    return a+a.T
@lru_cache(None)
def tables(n,th,d):
    lib=ct.CDLL(f'./lib{n}_{d}_fast.so')
    fast=lib.minimize
    fast.restype=ct.c_double
    fast.argtypes=[ct.c_void_p,ct.c_void_p,ct.c_int,ct.c_int,ct.c_int,ct.c_double,ct.c_int]
    check=lib.check_bound
    check.argtypes=[ct.c_int,ct.c_int,ct.c_int,ct.POINTER(ct.c_int64),ct.c_char_p,ct.c_char_p,ct.c_char_p,ct.c_char_p]
    check.restype=ct.c_int64
    ranks=bytes([9,3,4,3,2,4][:d])
    types=domains(n,th)
    coeff,rows=table.table(d,DEPTH,types)
    def verifier(buf,slots):
        assert len(buf)==2*sum(ranks)*n
        assert len(slots)==n*(n-1)//2
        return Q(check(d,rows,len(types),coeff,slots,ranks,buf,None),1<<42)
    return verifier,fast,np.array(types,float),ranks

def onesweep(task):
    n,th,miss,keys=task
    start=time.monotonic()
    u=np.triu_indices(n,1)
    records=[]
    failed=[]
    hist=[0,0,0]
    worst=Q(1)
    for key in keys:
        a=adj(key)
        assert len(a)==n and a.sum()==2*(3*n-6-miss)
        assert min(a.sum(axis=0))>=4 and max(a.sum(axis=0))<=6
        m=(a@a)[u]
        ids=np.where(a[u]>0,m==0,2+m).astype('u1')
        for d in [5,6] if n>16 else [5]:
            verifier,fast,types,ranks=tables(n,th,d)
            g=types[ids]
            V=np.empty((sum(ranks),n))
            score=fast(g.ctypes.data,V.ctypes.data,115,135,90,.024,1)
            if score>0:
                q=np.rint(V*32768)
                if np.all(q<32768) and np.all(q>=-32768):
                    buf=q.astype('<i2').tobytes()
                    bound=verifier(buf,ids.tobytes())
                    if bound>U0[n]:
                        records.append(key+bytes([d])+buf)
                        hist[d-5]+=1
                        worst=min(worst,bound-U0[n])
                        break
        else:
            failed.append(key)
            hist[2]+=1
    return n,th,miss,hist,worst,records,failed,time.monotonic()-start

def setup_jobs(size,params):
    for n,th in params:
        for miss in MISSES:
            src=Path(f'../census/{n}-{FAMILY}{miss}.g6')
            if FAMILY=='extra' and n==18: src=Path(f'../geometry/{n}-extra{miss}.g6')
            sample=Path(f'{OUT}/{n}-d{miss}.g6')
            if sample.exists():
                keys=sample.read_bytes().splitlines()
            else:
                keys=src.read_bytes().splitlines()
                if len(keys)>size:
                    rng=random.Random(20261215000+10*n+miss)
                    keys=rng.sample(keys,size)
                sample.write_bytes(b'\n'.join(keys)+b'\n')
            assert len(keys)==len(set(keys))
            yield n,th,miss,keys
def run(workers,size,params):
    Path(OUT).mkdir(exist_ok=True)
    jobs=list(setup_jobs(size,params))
    print('n theta missing sample degree5 extra6 open worst_margin cpu_s',flush=True)
    with mp.Pool(workers) as pool:
        for n,th,miss,keys in jobs:
            name=f'{OUT}/{n}-{th}-d{miss}'
            hist=np.zeros(3,dtype=int)
            worst=Q(1)
            cpu=0.
            tasks=[(n,th,miss,keys[i:i+48]) for i in range(0,len(keys),48)]
            with gzip.open(name+'.gz','wb',compresslevel=2) as certs, open(name+'.left','wb') as left:
                for n1,t1,m1,h,w,records,failed,seconds in pool.imap(onesweep,tasks):
                    assert (n1,t1,m1)==(n,th,miss)
                    hist+=h; worst=min(worst,w);cpu+=seconds
                    certs.writelines(records)
                    left.writelines(k+b'\n' for k in failed)
            assert sum(hist)==len(keys)
            print(n,th,miss,len(keys),*hist,f'{float(worst):.8g}',f'{cpu:.2f}',flush=True)
if __name__=='__main__':
    run(int(sys.argv[1]),int(sys.argv[2]),[tuple(map(int,s.split(','))) for s in sys.argv[3:]])
