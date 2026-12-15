"""Bundle the exact binary cut witnesses, stage lists, and boundary boxes for replay."""
import os,hashlib,json,sys,shutil
from pathlib import Path
from fixedcover import *
from verify_fixed import checked_boxes,bridge
def digest(path):
 with path.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def cleandir(file):
 if file.is_file():raise FileExistsError(file)
 file.mkdir(parents=True,exist_ok=True)
def bundle(version,requests,folder):
 """Each named version freezes a prefix of each graph's sequence of cuts."""
 dest=Path(folder)/version
 cleandir(dest)
 info={}
 for tag,k in requests.items():
  inp=Path('fixed')/tag
  out=dest/tag
  cleandir(out)
  stages=json.loads((inp/'cuts.json').read_text())[:k]
  assert len(stages)==k
  b=fixed_start(tag);count=0
  for stage in stages:
   g=group(b)
   for i,j,w in stage:
    s=orbit(g,j)
    file=key(cut(b,i,s,w),i,s,w)+'.gz'
    if (out/file).exists():assert digest(out/file)==digest(inp/file)
    else:os.link(inp/file,out/file)
    count+=1
   replay_stage(b,stage,inp,False)
  assert len(list(out.glob('*.gz')))==count
  assert b==json.loads((inp/(version+'.json')).read_text())
  (out/'cuts.json').write_text(json.dumps(stages,separators=(',',':'))+'\n')
  (out/'terminal.json').write_text(json.dumps(b,separators=(',',':'))+'\n')
  info[tag]=dict(stages=k,cuts=count,key=next(key0 for key0 in d['cases'] if key0.startswith(tag)))
  print(tag,info[tag],flush=True)
 (dest/'manifest.json').write_text(json.dumps(info,indent=2)+'\n')
 files=sorted(p for p in dest.rglob('*') if p.is_file() and p!=dest/'SHA256SUMS')
 with (dest/'SHA256SUMS').open('w') as f:
  for p in files:print(digest(p),'',str(p.relative_to(dest)),file=f)
 print('Witness files',len(files),'bytes',sum(p.stat().st_size for p in files),'SHA256SUMS digest',digest(dest/'SHA256SUMS'))
def audit(folder,tags=None):
 folder=Path(folder)
 info=json.loads((folder/'manifest.json').read_text())
 if tags is None:tags=list(info)
 boxes=checked_boxes({k:info[k]['stages'] for k in tags},folder)
 for tag,b in boxes.items():
  assert b==json.loads((folder/tag/'terminal.json').read_text())
  assert [k for k in d['cases'] if k.startswith(tag)]==[info[tag]['key']]
 print('PASS terminal files',*tags,flush=True)
 return boxes
if __name__=='__main__':
 if sys.argv[1]=='pack':
  req={tag:int(n) for tag,n in (s.split(':') for s in sys.argv[3:])}
  bundle(sys.argv[2],req,Path('release'))
 else:
  boxes=audit(sys.argv[1],sys.argv[2:] or None)
  cert=os.environ.get('CERT')
  if cert:bridge(Path(cert),boxes)

