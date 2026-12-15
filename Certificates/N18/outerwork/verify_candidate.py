"""Audit one exterior cover and the exact boundary of its unexcluded domain.
Run in this directory, with PACKAGE pointing at the study root if needed.
"""
from cover18 import *
from pathlib import Path
import tempfile,subprocess,hashlib
def check_input():
 # Recreate from the exact graph and pair products, with no solver.
 prev=Path.cwd()
 sys.path.insert(0,str(src/'study'))
 import cover
 os.chdir(src)
 try:
  assert data==cover.build()
 finally:os.chdir(prev)
 assert graph['threshold_milli']==370 and len(pairs)==153
 A=graph['adjacency']
 for p in graph['automorphisms']:
  assert sorted(p)==list(range(18))
  assert all(A[p[i]][p[j]]==A[i][j] for i,j in pairs)
 assert tuple(range(P)) in perms
 assert all(tuple(p[j] for j in q) in perms for p in perms for q in perms)
 for o in data['orbits']:
  m=set(o['members'])
  assert {p[min(m)] for p in perms}==m
  assert all({p[i] for i in m}==m for p in perms)
 assert all(p.index(e) in o['members'] for p in perms for o in data['orbits'] for e in o['members'])
def check_stage(box,stage,output):
 assert all(box[j]==box[p[j]] for p in perms for j in range(P))
 assert stage and len({i for i,w,code in stage})==len(stage)
 count=0;worst=10**18;depth=0
 for i,w,code in stage:
  assert type(i)==int and 0<=i<35 and type(w)==int
  b=make(box,i,w)
  assert b is not None
  assert code==f'{i:02d}-{w}-{hashlib.sha256(json.dumps(b).encode()).hexdigest()[:10]}'
  with gzip.open(output/(code+'.gz')) as f:
   k,g,t=Proof(b,i).verify(f)
  count+=k;worst=min(worst,g);depth=max(depth,t)
 for i,w,code in stage:apply(box,i,w)
 print('cuts',len(stage),'leaves',count,'max depth',depth,'least lower bound / 2^-42',worst,flush=True)
 return count,worst
def replay(box,output,target=None):
 manifest=json.loads((output/'cover.json').read_text())
 assert len(list(output.glob('*.gz')))==sum(len(s) for s in manifest)
 count=0;worst=10**18
 with tempfile.TemporaryDirectory(dir='.') as tmp:
  obj=str((Path(tmp)/'verify.so').resolve())
  subprocess.run([os.environ.get('CXX','g++'),'-O3','-std=c++20','-fPIC','-shared','verify.cpp','-o',obj],check=True)
  os.environ['KERNEL']=obj
  kernel.cache_clear()
  for stage in manifest:
   n,b=check_stage(box,stage,output)
   count+=n;worst=min(worst,b)
 assert worst>CUT and count>0
 assert all(box[j]==box[p[j]] for p in perms for j in range(P))
 if target:
  assert all(x<=a<b<=y for (a,b),(x,y) in zip(box,target,strict=True))
 print('PASS',sum(map(len,manifest)),'cuts',count,'leaves','least lower bound',str(Q(worst,1<<42)))
 print('Cut halfwidths / 10^-9',*summary(box))
 return box
if __name__=="__main__":
 check_input()
 target=start()
 easy=[(0,1),(0,2),(0,3),(0,7),(0,11),(1,16),(3,8),(3,14)]
 for o in data['orbits']:
  radius=100000000 if tuple(pairs[o['members'][0]]) in easy else 300000000
  c=o['center']
  for j in o['members']:
   target[j]=[max(target[j][0],c-radius),min(target[j][1],c+radius)]
 replay(start(),Path('evidence'),target)
 print('Terminal box inside .300, narrowed to .100 on',easy)

