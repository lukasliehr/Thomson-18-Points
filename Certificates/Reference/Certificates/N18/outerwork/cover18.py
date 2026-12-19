"""Exact interval, symmetry and integer leaf tests for the 18-point candidate graph."""
from fractions import Fraction as Q
import ctypes as ct
from functools import lru_cache
import sys,os,io,math,gzip,json,bisect
from pathlib import Path
HERE=Path(__file__).resolve().parent
src=Path(os.environ.get("PACKAGE",HERE/"src" if (HERE/"src/N18/cover.json").exists() else HERE.parents[1])).resolve()
sys.path.insert(0,str(src/'zonal'))
import table
if not __debug__ or sys.byteorder!='little':
 raise RuntimeError('Assertions and little endian required.')
D=6;LEVEL=5;S=1<<LEVEL;N=18;P=153;U=120084467448;unit=10**9
RANK=bytes([9,3,4,3,2,4]);L=36*sum(RANK)
CUT=U*(1<<42)//unit
data=json.loads((src/'N18/cover.json').read_text())
pairs=data['pairs']
graph=json.loads((src/'N18/graph.json').read_text())
perms=[tuple(pairs.index(sorted([p[i],p[j]])) for i,j in pairs) for p in graph['automorphisms']]
assert len(set(perms))==16
assert all(sorted(p)==list(range(P)) for p in perms)
def param(idx):
 c=data['cuts'][idx]
 orb=data['orbits'][c['orbit']]
 return orb['members'],orb['center'],int(c['side']=='high')
def start():
 return [v[:] for v in data['initial']]
def make(box,i,w):
 m,c,h=param(i)
 assert w>0
 k=c+(2*h-1)*w;e=m[0]
 if (2*h-1)*(box[e][h]-k)<=0:return
 assert box[e][0]<k<box[e][1]
 b=[v[:] for v in box];b[e][1-h]=k
 return b
def apply(box,i,w):
 assert make(box,i,w)
 m,c,h=param(i)
 for e in m:box[e][h]=c+(2*h-1)*w
def summary(box):
 return [(2*h-1)*(box[m[0]][h]-c) for m,c,h in map(param,range(35))]
@lru_cache(maxsize=1024)
def grid(a,b):
 u=table.chord(Q(b,unit));v=table.chord(Q(a,unit))+1
 return tuple((S-j)*u+j*v for j in range(S+1))
def need(box):
 return sorted(set(map(tuple,box)))
@lru_cache(maxsize=1024)
def coefficients(pair):
 a,b=pair
 coeff,rows=table.table(D,LEVEL,[(Q(a,unit),Q(b,unit))])
 assert rows==S*(2*D+2)
 return bytes(coeff)
@lru_cache(None)
def kernel():
 f=ct.CDLL(os.environ.get('KERNEL','./verify.so')).check_bound
 f.argtypes=[ct.c_int]*3+[ct.POINTER(ct.c_int64)]+[ct.c_char_p]*4
 f.restype=ct.c_int64
 return f
class Proof:
 def __init__(self,box,i,labels=None,geometry_only=False):
  self.box=box
  self.i=i
  m,c,h=param(i)
  if labels is not None:
   assert all(j in m for j in labels)
   m=labels
  e=m[0];self.e=e;self.h=h
  self.rows=S*(2*D+2);self.types=need(box)
  self.ids=bytes(self.types.index(tuple(v)) for v in box)
  assert 0<len(self.types)<=P
  if not geometry_only:
   raw=b''.join(map(coefficients,self.types))
   self.coeffs=(ct.c_int64*(len(raw)//8)).from_buffer_copy(raw)
   assert len(self.coeffs)==self.rows*(D+1)*len(self.types)
   self.kernel=kernel()
  self.grid=[grid(*v) for v in box]
  self.others=[(e,j) if h else (j,e) for j in m[1:]]
  self.base=bytes([0,S]*P)
  self.stab=[(p,[(s,t) for s,t in enumerate(p) if s!=t]) for p in perms if p[e]==e and all(box[p[j]]==box[j] for j in range(P)) and {p[j] for j in m}==set(m)]
 def score(self,buf,raw):
  assert len(buf)==L and len(raw)==2*P
  return self.kernel(D,self.rows,len(self.types),self.coeffs,self.ids,RANK,buf,raw)
 def narrow(self,raw):
  # For t_a >= t_b we have chord_a <= chord_b.
  z=bytearray(raw)
  for a,b in self.others:
   lo=z[2*a];hi=z[2*b+1]
   lower=self.grid[a][lo];upper=self.grid[b][hi]
   if lower>upper:return None
   z[2*a+1]=min(z[2*a+1],max(lo+1,bisect.bisect_left(self.grid[a],upper)))
   z[2*b]=max(z[2*b],min(hi-1,bisect.bisect_right(self.grid[b],lower)-1))
  return bytes(z)
 def children(self,z,i,j,common):
  assert 0<=i<P and z[2*i]<j<z[2*i+1]
  labels={i}
  for p,changes in self.stab:
   if p[i]!=i and all(z[2*a]==z[2*b] and z[2*a+1]==z[2*b+1] for a,b in changes):
    labels.add(p[i])
  for side in [0,1]:
   t=bytearray(z)
   for k in (labels if side==common else [i]):t[2*k+1-side]=j
   yield self.narrow(t)
 def verify(self,f):
  count=0;worst=10**18;depth=0
  def visit(z,d):
   nonlocal count,worst,depth
   depth=max(d,depth)
   b=f.read(1)[0]
   if z is None:
    assert b==254
   elif b==255:
    score=self.score(f.read(L),z)
    assert score>CUT
    worst=min(worst,score);count+=1
   else:
    j=f.read(1)[0]
    for child in self.children(z,b,j&127,j//128):visit(child,d+1)
  visit(self.base,0)
  assert not f.read(1)
  return count,worst,depth

