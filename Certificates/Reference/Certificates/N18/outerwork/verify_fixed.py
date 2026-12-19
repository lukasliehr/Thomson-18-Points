"""Recheck a sequence of labelled cuts for a noncandidate, then test a bridge."""
import tempfile,subprocess
from fixedcover import *
from verify_candidate import check_input
def prepare(tmp):
 check_input()
 here=Path.cwd()
 try:
  os.chdir(src)
  import grouped
  assert d==grouped.generate(Path('zonal/n18-refined.csv'))
 finally:os.chdir(here)
 obj=str((Path(tmp)/'verify.so').resolve())
 subprocess.run([os.environ.get('CXX','g++'),'-O3','-std=c++20','-fPIC','-shared',str(HERE/'verify.cpp'),'-o',obj],check=True)
 os.environ['KERNEL']=obj
 kernel.cache_clear()
def read_box(tag,folder,stages=None):
 path=folder/tag
 cutlist=json.loads((path/'cuts.json').read_text())
 box=fixed_start(tag)
 if stages is None:stages=len(cutlist)
 assert 0<stages<=len(cutlist)
 n=0;b=10**18
 for stage in cutlist[:stages]:
  nn,bb=replay_stage(box,stage,path)
  n+=nn;b=min(b,bb)
 assert n>0 and b>CUT
 full=next(h for h in d['cases'] if h.startswith(tag))
 print('PASS cuts',full,stages,'stages',sum(map(len,cutlist[:stages])),'cuts',n,'leaves','minimum',str(Q(b,1<<42)),flush=True)
 print('terminal widths / 10^-9',*wid(box),flush=True)
 return box
def checked_boxes(requests,folder=None):
 """Return boxes after complete verification of the stated numbers of stages."""
 if folder is None:folder=HERE/'fixed'
 assert requests
 with tempfile.TemporaryDirectory(dir=HERE) as tmp:
  prepare(tmp)
  return {tag:read_box(tag,Path(folder),n) for tag,n in requests.items()}
def bridge(cert,boxes):
 sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'bridge'))
 os.environ['STUDY']=str(src)
 from check import verify_domain,verify_penalty,unpack,check16
 if cert.suffix=='.gz':
  with gzip.open(cert) as f:ct=check16.Cert(json.load(f))
 else:ct=unpack(cert)
 for box in boxes.values():verify_domain(ct,box)
 if all(not any(row['extra']) for row in ct.pair.values()):
  score=check16.as_fraction(check16.verify(ct)['bound'])
  assert score>Q(U,unit)
  print('PASS excluded',*boxes,'energy lower bound',check16.dec_floor(score,15),flush=True)
  return
 c,B=verify_penalty(ct)
 _,center=check16.penalty_form(ct)
 for tag,box in boxes.items():
  lower=Q(0)
  for e,(l,h) in zip(pairs,box,strict=True):
   a=check16.as_fraction(center[tuple(e)])
   lower+=max(Q(0),Q(l,unit)-a,a-Q(h,unit))**2
  score=B+c*lower
  assert score>Q(U,unit)
  print('PASS excluded',tag,'energy lower bound',check16.dec_floor(score,15),flush=True)
def main(args):
 requests={}
 for a in args:
  tag,*k=a.split(':')
  assert len(k)<=1 and tag not in requests
  requests[tag]=int(k[0]) if k else None
 boxes=checked_boxes(requests,os.environ.get('OUTPUT'))
 cert=os.environ.get('CERT')
 if cert:bridge(Path(cert),boxes)
if __name__=='__main__':main(sys.argv[1:])

