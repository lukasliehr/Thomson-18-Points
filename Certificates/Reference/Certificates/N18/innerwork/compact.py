"""Generate or replay the compact first-pass graph exclusions. See section 12 of the manuscript."""
from pathlib import Path
import ctypes as ct
import gzip
import hashlib
import io
import multiprocessing as mp
import os
import sys
import time
import zipfile
from fractions import Fraction
import numpy as np

if not __debug__:
    raise RuntimeError("Run with assertions enabled")
ROOT = Path(os.environ["STUDY_ROOT"])
sys.path.insert(0,str(ROOT/'zonal'))
from histsweep import decode, tables, jobs, N, TH, U0, BLOCK
from histreplay import slots_for, adj

HERE = Path(__file__).resolve().parent
MAKE = sys.argv[1] == "make"
OUT = Path(os.environ.get("COMPACT", HERE / ("compact" if MAKE else "compact.zip")))
assert sys.argv[1] in ("make", "check")
WORKERS = int(sys.argv[2])
OLD = Path(os.environ['ORIGINAL']) if MAKE else None
LEGACY = Path(os.environ["LEGACY"]) if os.environ.get("LEGACY") else None
LEFT = Path(os.environ["WRITE_LEFT"]) if os.environ.get("WRITE_LEFT") else None
BUDGET = 13
MARGIN = 1 << 30
CUTOFF = U0[N]
PAIRS = np.triu_indices(18,1)
archive = None


def setup():
    global spectral, kernels, archive
    if not MAKE and OUT.is_file():
        with zipfile.ZipFile(OUT) as z:
            assert len(set(z.namelist()))==len(z.namelist())
            archive={name:z.read(name) for name in z.namelist()}
    spectral = ct.CDLL('./spectral.so')
    spectral.supports.argtypes = [ct.c_char_p]
    spectral.supports.restype = None
    spectral.supports(b'supports.txt')
    spectral.screen.argtypes = [ct.c_int, ct.c_char_p, ct.c_int, ct.c_int64, ct.c_double, ct.c_void_p]
    spectral.screen.restype = None
    kernels = {k: tables(N,TH,k) for k in (5,6)}


def rank_checks(raw, length, rounds, margin, momentum):
    result = np.empty(length, dtype='u1')
    assert len(raw) == 28*length and length <= BLOCK
    spectral.screen(length,raw,rounds,margin,momentum,result.ctypes.data)
    return result


def generate(slot,k,seed=1,full=False):
    check,solve,boxes,ranks = kernels[k]
    f = np.empty((sum(ranks),18))
    args = (210,240,180) if full else (115,135,90)
    grid = boxes[slot]
    value = solve(grid.ctypes.data,f.ctypes.data,*args,.024,seed)
    if value <= 0:
        return False
    q = np.rint(f*32768)
    if not (np.all(q>=-32768) and np.all(q<32768)):
        return False
    lo = check(q.astype('<i2').tobytes(),slot.tobytes())
    return lo > CUTOFF + (Fraction(1,10000 if seed==901 else 1000) if MAKE else 0)


def record(stream):
    code = stream.read(1)[0]
    assert code in range(7)
    if code not in (5,6):
        return code,b''
    nbytes = 36*sum(kernels[code][3])
    buf = stream.read(nbytes)
    assert len(buf)==nbytes
    return code,buf


def fallback(key,slot,path,index):
    # Every route through this fallback still requires a successful exact check.
    for momentum in (.5,.25):
        if rank_checks(key+b'\n',1,65,0,momentum)[0]:return
    for degree in (5,6):
        for seed in (901,*range(1,10)):
            if generate(slot,degree,seed,True):
                return
    if LEGACY is not None:
        with gzip.open(LEGACY/path,'rb') as f:
            for _ in range(index+1):k,buf=record(f)
        if k in (5,6) and kernels[k][0](buf,slot.tobytes())>CUTOFF:return
    raise AssertionError(f'No exact certificate recovered for {key!r}')


def process(args):
    fn,d,pos=args
    t=time.process_time()
    name=f'{fn.stem}-{pos//(28*BLOCK):05d}'
    path=name+'.gz'
    with fn.open('rb') as f:
        f.seek(pos)
        raw=f.read(28*BLOCK)
    keys=raw.splitlines()
    assert len(keys)*28==len(raw) and all(len(key)==27 for key in keys)
    slots=decode(raw,d)
    assert len(keys)==len(slots)
    compressed=archive[path] if archive is not None else ((OLD if MAKE else OUT)/path).read_bytes()
    data=io.BytesIO(gzip.decompress(compressed))
    records=[record(data) for key in keys]
    assert not data.read(1)
    if MAKE:
        assert all(code in (0,5,6) for code,buf in records)
        hits=rank_checks(raw,len(keys),BUDGET,MARGIN,.68)
        output=bytearray()
    else:
        mask=[i for i,(code,buf) in enumerate(records) if code==1]
        sub=b''.join(keys[i]+b'\n' for i in mask)
        hits=np.zeros(len(keys),dtype='u1')
        if mask:hits[mask]=rank_checks(sub,len(mask),BUDGET,0,.68)
    counts=np.zeros(8,dtype='i8')
    left=bytearray()
    for i,(key,(code,buf)) in enumerate(zip(keys,records)):
        slot=slots[i]
        if MAKE and code:
            if hits[i]:code,buf=1,b''
            elif code==5 and generate(slot,5):code,buf=2,b''
            elif generate(slot,code,901):code,buf=(4 if code==5 else 3),b''
        if code!=1 or not hits[i]:
            a=adj(key)
            assert np.array_equal(slot,slots_for(a,PAIRS,(a@a)[PAIRS]))
        if not code:left.extend(key+b'\n')
        elif code in (5,6):
            assert kernels[code][0](buf,slot.tobytes())>CUTOFF, key
        elif not MAKE and not (bool(hits[i]) if code==1 else generate(slot,6 if code==3 else 5,1 if code==2 else 901)):
            fallback(key,slot,path,i); counts[7]+=1
        counts[code]+=1
        if MAKE:output.extend(bytes([code])+buf)
    if MAKE:
        assert left==(OLD/(name+'.left')).read_bytes()
        (OUT/path).write_bytes(gzip.compress(output,compresslevel=7,mtime=0))
    if LEFT is not None:(LEFT/(name+'.left')).write_bytes(left)
    return counts,bytes(left),time.process_time()-t


def run():
    setup()
    if MAKE:OUT.mkdir(exist_ok=True,parents=True)
    if LEFT:LEFT.mkdir(exist_ok=True,parents=True)
    expected={}
    for family in ('hist','extra-hist'):
        for line in (ROOT/'census'/f'18-{family}.sha256').read_text().splitlines():
            h,f=line.split(); expected[Path(f).name]=h
    assert len(expected)==12
    start=time.monotonic()
    totals=np.zeros(8,dtype='i8')
    print('family graphs open rank3 uniform5 fixed6 fixed5 stored5 stored6 fallback cpu_s elapsed_s hash',flush=True)
    with mp.get_context("fork").Pool(WORKERS) as pool:
        for d in range(6):
            left=bytearray()
            for family in ('hist','extra-hist'):
                tasks=list(jobs(family,d))
                fn=Path(os.environ['INPUTDIR'])/f'18-{family}{d}.g6'
                assert all(file==fn for file,_,_ in tasks)
                digest=hashlib.sha256(fn.read_bytes()).hexdigest()
                assert digest==expected[fn.name]
                counts=np.zeros(8,dtype='i8')
                cpu=0.
                for k,(cnt,raw,sec) in enumerate(pool.imap(process,tasks)):
                    counts+=cnt; cpu+=sec; left.extend(raw)
                    if k%50==49: print('progress',fn.stem,k+1,counts.tolist(),round(time.monotonic()-start,1),flush=True)
                seen=sum(counts[:7])
                assert seen*28==fn.stat().st_size
                print(fn.stem,seen,*counts,round(cpu,2),round(time.monotonic()-start,1),digest,flush=True)
                totals+=counts
            reference=ROOT/'zonal'/'hist'/f'18-37-d{d}.left'
            assert left==reference.read_bytes()
            if LEFT: (LEFT/reference.name).write_bytes(left)
    assert sum(totals[:7])==2612771 and totals[0]==3503
    print('PASS',sum(totals[:7]),'records, exact open lists match the six original .left files.',flush=True)
    print('TOTAL',*totals,flush=True)
if __name__=='__main__':run()
