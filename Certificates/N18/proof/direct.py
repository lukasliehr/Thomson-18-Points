"""Independent integer-only alternative to the rank and single-box stage."""
import ctypes as ct,gzip,sys,os,multiprocessing as mp,subprocess
from fractions import Fraction as Q
from pathlib import Path
if not __debug__ or sys.byteorder!='little':raise RuntimeError('Assertions and little endian required.')
ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/'zonal'))
import table
a,b=Q(37,100),Q(744,1000)
bounds=[(Q(60,100),b),(Q(45,100),b),(a,b),(Q(-1),Q(-18,100))]
for c in range(1,7):
    bounds.append((2*c*a*a/(1+(c-1)*b)-1,Q(25 if c==1 else 36,100)))
bounds.extend([(lo,a) for lo,hi in bounds[5:10]])
assert len(bounds)==15
def make(d):
    cells,r=table.table(d,4,bounds)
    assert r==16*(2*d+2) and len(cells)==15*r*(d+1)
    return (ct.c_int64*len(cells))(*(cells[(i*r+j)*(d+1)+k] for i in range(15) for k in range(d+1) for j in range(r)))
def worker(job):
    path,pos,archive=job
    with path.open('rb') as f:
        f.seek(pos*28*4096)
        g=f.read(28*4096)
    assert len(g)%28==0 and 0<len(g)<=28*4096
    n=len(g)//28
    data=gzip.decompress((archive/f'{path.stem}-{pos:05}.gz').read_bytes())
    assert n<=len(data)<=901*n
    tags=ct.create_string_buffer(n)
    bound=check(n,g,data,len(data),t5,t6,tags)
    assert bound>0,(path,pos)
    codes=tags.raw
    return (n,codes.count(5),codes.count(6),bound,b''.join(g[i*28:i*28+28] for i,c in enumerate(codes) if c==0))
def run(folder,workers):
    global check,t5,t6
    so=Path(os.environ['SCRATCH'])/'whole.so'
    subprocess.run(['g++','-std=c++20','-O3','-march=native','-fPIC','-shared',str(Path(__file__).with_suffix('.cpp')),'-o',str(so)],check=True)
    check=ct.CDLL(str(so)).verify_whole
    check.restype=ct.c_int64
    check.argtypes=[ct.c_int,ct.c_char_p,ct.c_char_p,ct.c_int,ct.POINTER(ct.c_int64),ct.POINTER(ct.c_int64),ct.c_void_p]
    t5,t6=make(5),make(6)
    counts=[0,0,0,0];least=1<<62;blocks=0
    with mp.get_context('fork').Pool(workers) as pool:
        for d in range(6):
            tasks=[];left=bytearray();total=0
            for family in ('hist','extra-hist'):
                path=Path(os.environ['INPUTDIR'])/f'18-{family}{d}.g6'
                size=path.stat().st_size
                assert size%28==0
                total+=size//28
                tasks.extend((path,j,folder) for j in range((size//28+4095)//4096))
            seen=0
            for n,m5,m6,low,out in pool.imap(worker,tasks):
                assert n*28==(m5+m6)*28+len(out)
                seen+=n;blocks+=1;least=min(least,low);left.extend(out)
                counts[0]+=n;counts[1]+=m5;counts[2]+=m6;counts[3]+=len(out)//28
            assert seen==total and left==(ROOT/f'zonal/hist/18-37-d{d}.left').read_bytes()
            print('Direct factor check',d,seen,len(left)//28,flush=True)
    margin=Q(least,1<<42)-Q(120084467448,10**9)
    assert blocks==645 and counts[0]==2612771 and counts[3]==3503 and margin>0
    print('PASS direct whole-graph exclusions, total, degree 5, degree 6, remaining',*counts,'margin',margin)
if __name__=='__main__':run(Path(sys.argv[1]),int(sys.argv[2]))
