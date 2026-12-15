"""Store the branch choices and reconstruct every witness from a deterministic search.

No floating-point result is trusted. The resulting trees still need complete
integer replay by release.audit(). The SHA-256 compares uncompressed bytes.
"""
import base64,ctypes as ct,gzip,hashlib,io,json,lzma,multiprocessing as mp
import os,subprocess,sys,tempfile,time
from pathlib import Path
from fixedcover import *
import release
def shape(raw):
 # Strip all 900 factor bytes per leaf.
 out=bytearray();i=0
 while i<len(raw):
  t=raw[i];out.append(t);i+=1
  if t==255:i+=L
  elif t!=254:out.append(raw[i]);i+=1
 assert i==len(raw)
 return bytes(out)
def pack(src_dir,path):
 manifest=json.loads((src_dir/'manifest.json').read_text())
 payload=dict(manifest=manifest,graphs={})
 for tag in manifest:
  src=src_dir/tag;items={}
  for f in sorted(src.glob('*.gz')):
   raw=gzip.decompress(f.read_bytes())
   items[f.name]=[hashlib.sha256(raw).hexdigest(),base64.b64encode(shape(raw)).decode()]
  payload['graphs'][tag]=dict(cuts=json.loads((src/'cuts.json').read_text()),
    terminal=json.loads((src/'terminal.json').read_text()),items=items)
 with lzma.open(path,'wt',preset=4) as f:json.dump(payload,f,separators=(',',':'))
 print(path,path.stat().st_size)
def jobs(index,stream,chunk):
 # Cover the full tree by disjoint subtrees of moderate size. Regenerate
 # ancestors of each subtree from their paths so workers are independent.
 paths={}
 def scan(pos):
  a=stream[pos]
  if a in (254,255):return pos+1
  assert a<P
  mid=scan(pos+2)
  end=scan(mid)
  paths[pos]=(mid,end)
  return end
 assert scan(0)==len(stream)
 def split(start,stop,path):
  if stop-start<chunk or stop-start==1:
   yield index,start,stop,path
   return
  mid,end=paths[start]
  assert end==stop
  left=path+[(stream[start],stream[start+1],0)]
  right=path+[(stream[start],stream[start+1],1)]
  yield from split(start+2,mid,left)
  yield from split(mid,end,right)
 yield from split(0,len(stream),[])
def generate(arg):
 import numpy as np
 index,start,stop,path=arg
 pp,stream,_,_=sources[index]
 grid=np.array(pp.grid)/(S*unit)
 vals=1-.5*grid**2
 ix=np.arange(P)
 def fit(z,v):
  r=np.frombuffer(z,dtype='u1')
  g=np.empty((P,2))
  g[:,0]=vals[ix,r[1::2]];g[:,1]=vals[ix,r[::2]]
  if v is None:
   v=np.empty((25,N))
   fast(g.ctypes.data,v.ctypes.data,130,220,210,.025,3)
  else:
   v=v.copy()
   fast(g.ctypes.data,v.ctypes.data,6,48,62,.025,0)
  return v
 z=pp.base;v=None
 for i,j,side in path:
  v=fit(z,v)
  z=list(pp.children(z,i,j&127,j//128))[side]
 raw=io.BytesIO()
 def fill(pos,z,v):
  i=stream[pos];raw.write(bytes([i]))
  if z is None:
   assert i==254
   return pos+1
  v=fit(z,v)
  if i==255:
   q=np.rint(v*32768)
   assert q.min()>=-32768 and q.max()<32768
   raw.write(q.astype('<i2').tobytes())
   return pos+1
  j=stream[pos+1];raw.write(bytes([j]));pos+=2
  for child in pp.children(z,i,j&127,j//128):
   pos=fill(pos,child,v)
  return pos
 assert fill(start,z,v)==stop
 return index,start,stop,raw.getvalue()
def construct(path,dest,workers):
 global sources,fast
 import numpy
 dest.mkdir(parents=True,exist_ok=True)
 with lzma.open(path,'rt') as f:payload=json.load(f)
 manifest=payload['manifest']
 (dest/'manifest.json').write_text(json.dumps(manifest,indent=2)+'\n')
 sources=[];tasks=[];segments=[];cached=0
 for tag in manifest:
  assert tag.isalnum()
  graphdata=payload['graphs'][tag]
  box=fixed_start(tag);out=dest/tag
  out.mkdir(exist_ok=True)
  for field in ('cuts','terminal'):
   (out/(field+'.json')).write_text(json.dumps(graphdata[field],separators=(',',':'))+'\n')
  for stage in graphdata['cuts']:
   G=group(box)
   for i,j,w in stage:
    s=orbit(G,j);b=cut(box,i,s,w);name=key(b,i,s,w)+'.gz'
    checksum,encoded=graphdata['items'].pop(name)
    stream=base64.b64decode(encoded,validate=True)
    target=out/name
    if target.exists() and hashlib.sha256(gzip.decompress(target.read_bytes())).hexdigest()==checksum:
     cached+=1
     continue
    index=len(sources)
    sources.append((Proof(b,i,s,geometry_only=True),stream,target,checksum))
    batch=list(jobs(index,stream,3000))
    tasks.extend(batch);segments.append({a:None for _,a,e,prefix in batch})
   replay_stage(box,stage,out,False)
  assert box==graphdata['terminal'] and not graphdata['items']
 print('regenerating',len(sources),'trees from',len(tasks),'subtrees',flush=True)
 start=time.monotonic();done=0
 with tempfile.TemporaryDirectory(dir=dest) as tmp:
  lib=Path(tmp)/'proposal.so'
  subprocess.run([os.environ.get('CXX','g++'),'-std=c++20','-Ofast','-march=native','-mprefer-vector-width=512','-fPIC','-shared',str(HERE/'simd.cpp'),'-o',str(lib)],check=True)
  fast=ct.CDLL(str(lib.resolve())).minimize
  fast.restype=ct.c_double
  fast.argtypes=[ct.c_void_p,ct.c_void_p,ct.c_int,ct.c_int,ct.c_int,ct.c_double,ct.c_int]
  with mp.get_context('fork').Pool(workers) as pool:
   for n,(ix,a,e,blob) in enumerate(pool.imap_unordered(generate,tasks)):
    parts=segments[ix]
    assert parts[a] is None;parts[a]=e,blob
    if all(v is not None for v in parts.values()):
     _,stream,target,checksum=sources[ix]
     f=io.BytesIO();last=0
     for k,(end,raw) in sorted(parts.items()):
      f.write(stream[last:k]);f.write(raw);last=end
     f.write(stream[last:])
     data=f.getvalue()
     if hashlib.sha256(data).hexdigest()!=checksum:
      raise RuntimeError(f'Numerical factors differ at {target}. Use retained full witnesses.')
     with target.open('wb') as out,gzip.GzipFile(target.stem,mode='wb',fileobj=out,compresslevel=2,mtime=0) as g:g.write(data)
     parts.clear();done+=1
    if n%100==99:print('chunks',n+1,'trees',done,'s',round(time.monotonic()-start,1),flush=True)
 assert done==len(sources)
 assert done+cached==sum(r['cuts'] for r in manifest.values())
 print('PASS uncompressed SHA-256 digests',done+cached,'trees,',done,'generated,',cached,'already present',flush=True)
if __name__=='__main__':
 if sys.argv[1]=='pack':pack(Path(sys.argv[2]),Path(sys.argv[3]))
 elif sys.argv[1]=='build':
  construct(Path(sys.argv[2]),Path(sys.argv[3]),int(sys.argv[4]))
 else:
  construct(Path(sys.argv[1]),Path(sys.argv[2]),int(sys.argv[3]))
  boxes=release.audit(Path(sys.argv[2]))
  if os.environ.get('CERT'):release.bridge(Path(os.environ['CERT']),boxes)

