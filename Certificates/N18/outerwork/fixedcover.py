from cover18 import *
from hull import d
from hashlib import sha256
easy={(0,1),(0,2),(0,3),(0,7),(0,11),(1,16),(3,8),(3,14)}
def group(box):
 return [p for p in perms if all(box[p[j]]==box[j] for j in range(P))]
def orbit(g,j):
 return sorted({p[j] for p in g})
def targets(box,large=300,small=130):
 g=group(box)
 for i in range(35):
  m,c,h=param(i)
  for j in m:
   s=orbit(g,j)
   assert set(s)<=set(m)
   if j!=min(s):continue
   w=(small if tuple(pairs[m[0]]) in easy else large)*1000000
   current=(2*h-1)*(box[j][h]-c)
   if current>w:yield i,s,w,current
def cut(box,i,s,w):
 m,c,h=param(i)
 b=[v[:] for v in box];j=s[0];k=c+(2*h-1)*w
 assert type(w)==int and w>0
 assert b[j][0]<k<b[j][1]
 b[j][1-h]=k
 return b
def keep(box,i,s,w):
 m,c,h=param(i)
 for j in s:
  assert bcheck(box,j,c+(2*h-1)*w)
  box[j][h]=c+(2*h-1)*w
def bcheck(box,j,k):return box[j][0]<k<box[j][1]
def key(b,i,s,w):
 return f'{i:02d}-{s[0]}-{w}-{sha256(json.dumps(b).encode()).hexdigest()[:10]}'
def fixed_start(tag):
 keys=[k for k in d['cases'] if k.startswith(tag)]
 assert len(keys)==1
 c=d['cases'][keys[0]]
 assert c['family'] in ('flip','deletion')
 return [v[:] for v in c['box']]
def wid(box):
 return [max((2*h-1)*(box[j][h]-c) for j in m) for m,c,h in map(param,range(35))]
def replay_stage(box,stage,output,verify=True):
 used=set();g=group(box)
 count=0;worst=10**18
 for i,j,w in stage:
  assert type(i)==type(j)==type(w)==int
  assert 0<=i<35 and 0<=j<P
  s=orbit(g,j)
  assert j==min(s)
  assert (i,j) not in used
  used.add((i,j))
  b=cut(box,i,s,w)
  if verify:
   with gzip.open(output/(key(b,i,s,w)+'.gz')) as f:
    l,m,r=Proof(b,i,s).verify(f)
   count+=l;worst=min(worst,m)
 for i,j,w in stage:keep(box,i,orbit(g,j),w)
 return count,worst

