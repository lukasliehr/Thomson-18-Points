"""Reconstruct the original graph6 and low-rank factor trees from their saved shapes."""
import ctypes as ct
import gzip, io, os, sys, json, hashlib, time
from pathlib import Path
from functools import lru_cache
import multiprocessing as mp
import numpy as np

if not __debug__: raise RuntimeError("Run with assertions enabled")
ROOT=Path(os.environ['STUDY_ROOT'])
sys.path.insert(0,str(ROOT/'zonal'))
from census_test import adj, domains as old_domains
from histsweep import boxes
from histreplay import slots_for
from refine import narrower
from table import chord
N=18; D=6; P=153; BYTES=900
PAIRS=np.triu_indices(18,1)
def digest(buf):return hashlib.sha256(buf).hexdigest()
def files():
    for stage in ['cuts','deep','last']:
        for d in range(6):yield f'hist/18-37-d{d}.{stage}.gz'
    for line in (ROOT/'zonal/tri-transfer.log').read_text().splitlines()[1:]:
        _,old,state,*_=line.split()
        if state=='tree':yield f'full/18_{old}.tree.gz'
    for line in (ROOT/'zonal/refine-replay.log').read_text().splitlines():
        p=line.split()
        if len(p)>=2 and p[1]=='1':yield f'hist/{p[0]}.ref.gz'

@lru_cache(None)
def kernel(tag):
    lib=ct.CDLL(f'./lib18_6_{tag}.so')
    fast=lib.minimize
    fast.restype=ct.c_double
    fast.argtypes=[ct.c_void_p,ct.c_void_p,ct.c_int,ct.c_int,ct.c_int,ct.c_double,ct.c_int]
    return fast
@lru_cache(None)
def grid(kind):
    types={'ordinary':boxes,'transfer':old_domains,'refine':narrower}[kind](18,37)
    return np.array([(chord(hi),chord(lo)+1) for lo,hi in types],float)/1.e9
def coords(kind,key):
    a=adj(key)
    common=(a@a)[PAIRS]
    slots=np.where(a[PAIRS]>0,common==0,2+common).astype('u1') if kind=='transfer' else slots_for(a,PAIRS,common)
    return grid(kind)[slots]
def kinds(path):
    if path.startswith('full/'):return 'transfer','stable'
    if path.endswith('.ref.gz'):return 'refine','quick'
    if path.endswith('.cuts.gz'):return 'ordinary','stable'
    return 'ordinary','quick'
import struct
import zlib
import zipfile


def repack(raw, head):
    z=zlib.compressobj(2,zlib.DEFLATED,-15)
    return bytes.fromhex(head)+z.compress(raw)+z.flush()+struct.pack('<II',zlib.crc32(raw),len(raw))


def encode(path):
    original=(Path(os.environ['ORIGINAL'])/path).read_bytes()
    assert original[:4]==b'\x1f\x8b\x08\x08'
    head=original[:original.index(b'\0',10)+1].hex()
    raw=gzip.decompress(original)
    assert repack(raw,head)==original
    source=io.BytesIO(raw)
    runs=[]
    while key:=source.read(27):
        assert len(key)==27 and key[0]==81
        pos=source.tell()-27
        shape=bytearray(key)
        nodes=1
        leaves=0
        while nodes:
            t=source.read(1)[0]
            shape.append(t)
            if t==255:
                assert len(source.read(BYTES))==BYTES
                leaves+=1
                nodes-=1
            else:
                assert t<P
                shape.extend(source.read(1))
                nodes+=1
        assert len(shape)==27+3*leaves-2
        runs.append((bytes(shape),digest(raw[pos:source.tell()]),leaves))
    return runs,dict(header=head,compressed=digest(original),raw=digest(raw),
                     leaves=sum(r[-1] for r in runs),roots=len(runs),bytes=len(original))


def pack(dst):
    catalog={}
    with zipfile.ZipFile(dst,'w') as archive:
        for path in files():
            assert path not in catalog
            trees,data=encode(path)
            catalog[path]=data
            compact=b''.join(struct.pack('<I',count)+bytes.fromhex(h)+shape for shape,h,count in trees)
            archive.writestr(zipfile.ZipInfo(path),compact,compress_type=zipfile.ZIP_DEFLATED,compresslevel=7)
            print('encode',path,data['roots'],data['leaves'],data['compressed'],flush=True)
        archive.writestr(zipfile.ZipInfo('index.json'),json.dumps(catalog,sort_keys=True,indent=2).encode())
    print('Packed',len(catalog),'streams,',sum(c['roots'] for c in catalog.values()),'roots,',
          sum(c['leaves'] for c in catalog.values()),'leaves,',sum(c['bytes'] for c in catalog.values()),'original bytes.',flush=True)


def job(task):
    path,index,shape,expected,leaves=task
    start=time.process_time()
    key=shape[:27]
    kind,tag=kinds(path)
    fast=kernel(tag)
    base=coords(kind,key)
    output=bytearray(key)
    source=io.BytesIO(shape[27:])

    def visit(cuts,V):
        i=source.read(1)[0]
        output.append(i)
        g=np.ascontiguousarray(1-.5*(base[:,:1]+(base[:,1:]-base[:,:1])*cuts[:,::-1]/32)**2)
        args=(130,220,210,.025,3) if V is None else (15,85,110,.025,0)
        V=np.empty((25,18)) if V is None else V.copy()
        fast(g.ctypes.data,V.ctypes.data,*args)
        if i==255:
            output.extend(np.rint(V*32768).astype('<i2').tobytes())
        else:
            j=source.read(1)[0]
            output.append(j)
            assert i<P and cuts[i,0]<j<cuts[i,1]
            L,R=cuts.copy(),cuts.copy()
            L[i,1]=R[i,0]=j
            visit(L,V)
            visit(R,V)
    visit(np.tile(np.array([0,32],dtype='u1'),(P,1)),None)
    assert not source.read(1)
    assert len(output)==len(shape)+leaves*BYTES
    valid=digest(output)==expected
    return path,index,bytes(output),leaves,valid,time.process_time()-start


def unpack(src,workers,destination):
    start=time.monotonic()
    with zipfile.ZipFile(src) as archive:
        catalog=json.loads(archive.read('index.json'))
        assert sorted(catalog)==sorted(files()) and len(catalog)==53
        assert len(archive.namelist())==1+len(catalog)
        tasks=[]
        chunks={}
        for path,data in catalog.items():
            raw=io.BytesIO(archive.read(path))
            chunks[path]=[None]*data['roots']
            count=0
            for index in range(data['roots']):
                leaves=struct.unpack('<I',raw.read(4))[0]
                assert 1<=leaves<=32500
                expected=raw.read(32).hex()
                shape=raw.read(27+3*leaves-2)
                assert len(shape)==27+3*leaves-2
                tasks.append((path,index,shape,expected,leaves))
                count+=leaves
            assert not raw.read(1) and count==data['leaves']
    assert len(tasks)==3433
    total=0; cpu=0.;failed=set()
    with mp.get_context('fork').Pool(workers) as pool:
        for k,r in enumerate(pool.imap_unordered(job,sorted(tasks,key=lambda task:-task[-1])),1):
            path,index,buf,leaves,ok,seconds=r
            chunks[path][index]=buf
            total+=leaves
            cpu+=seconds
            if not ok:
                print('Tree payload mismatch',path,index,buf[:27],flush=True)
                failed.add(path)
            if k<10 or k%50==0 or k==len(tasks):
                print(k,'roots',total,'leaves',round(cpu,2),'cpu_s',round(time.monotonic()-start,2),'elapsed_s',len(failed),'mismatching streams',flush=True)
    # Files are never written over an existing source. A supplied legacy
    # fallback must have exactly the compressed digest in the catalog.
    recovered=[]
    for path,rows in chunks.items():
        data=catalog[path]
        raw=b''.join(rows)
        output=None
        if digest(raw)==data['raw']:
            buf=repack(raw,data['header'])
            if digest(buf)==data['compressed']:output=buf
        if output is None:
            if 'LEGACY_TREES' not in os.environ:
                raise RuntimeError(f'Cannot reconstruct {path} here. Set LEGACY_TREES to the original zonal folder.')
            output=(Path(os.environ['LEGACY_TREES'])/path).read_bytes()
            recovered.append(path)
        assert digest(output)==data['compressed'] and digest(gzip.decompress(output))==data['raw']
        dst=destination/path
        dst.parent.mkdir(parents=True,exist_ok=True)
        with dst.open('xb') as f:f.write(output)
        print('wrote',path,len(rows),data['leaves'],data['compressed'],flush=True)
    print('PASS',len(chunks),'streams,',len(tasks),'trees,',total,'leaves,',len(recovered),'legacy streams.',flush=True)


if __name__=='__main__':
    if sys.argv[1]=='pack':
        pack(Path(sys.argv[2]))
    else:
        assert sys.argv[1]=='unpack'
        unpack(Path(sys.argv[2]),int(sys.argv[3]),Path(sys.argv[4]))
