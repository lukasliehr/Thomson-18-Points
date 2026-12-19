from cover18 import *
d=json.loads((src/'N18/domains.json').read_text())
assert d['pairs']==pairs and d['unit']==unit==data['unit']
def hull(kinds):
 box=start()
 for family in kinds.split(','):
  entry=d['groups' if family in d['groups'] else 'cases'][family]['box']
  for o in data['orbits']:
   m=o['members'];l=min(entry[j][0] for j in m);h=max(entry[j][1] for j in m)
   for j in m:box[j]=[min(l,box[j][0]),max(h,box[j][1])]
 return box
if __name__=="__main__":
 from search import *
 kinds=sys.argv[1]
 box=hull(kinds);manifest=[]
 output.mkdir(exist_ok=True)
 file=output/'cover.json'
 if file.exists():
  manifest=json.loads(file.read_text())
  for stage in manifest:
   for i,w,code in stage:assert code==key(make(box,i,w),i,w)
   for i,w,code in stage:apply(box,i,w)
 print('start',*[round(t/unit,6) for t in summary(box)],flush=True)
 with mp.get_context('fork').Pool(int(os.environ.get("WORKERS",13))) as pool:
  for arg in sys.argv[2:]:
   name,limit=arg.split(':')
   plan=list(map(int,Path(name).read_text().split()))
   assert len(plan)==35
   fixed(box,plan,int(limit),pool,manifest)

