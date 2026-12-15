"""Replay the three-point and marked-pair inequalities on 18 charges.

Run in this directory with python-flint and a C++20 compiler supporting __int128.
Use the separate ../separation/check.py for the input separation and central gap.
"""
import json, os, sys, tempfile, subprocess
from fractions import Fraction as Q
from multiprocessing import Pool
from pathlib import Path
import polynomial
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"separation"))
import marked

def name(m,i):
    if m: return "exact12.json" if i==37 else f"exact.{i}.json"
    s="-" if i<0 else ""
    return f"noneexact{s}.{abs(i):02d}.json"

def unmarked(job):
    m,i,folder=job
    fn=name(m,i)
    d=json.loads(Path(fn).read_text(),parse_float=Q)
    if d["t"]!=Q(i,100) or d["theta"]!=Q(37,100) or d["common"]!=m:
        raise ValueError(f"Bad metadata in {fn}")
    path=os.path.join(folder,fn+".coefficients")
    polynomial.run(fn,path)
    with open(path) as f:
        print("Checking unmarked triples",fn,flush=True)
        subprocess.run([os.path.join(folder,"verify")],stdin=f,check=True)
    os.unlink(path)
    print("Unmarked PASS",fn,flush=True)

def anchors(job):
    m,i,j,domain,folder=job
    path=name(m,i)+","+name(m,j)
    marked.run(path,marked.Q(i,100),marked.Q(j,100),domain,exe=os.path.join(folder,"marked"))

def replay(workers):
    if not __debug__: raise RuntimeError("Run with Python assertions enabled")
    chains=[(0,[-18,-16,-14,-12,-8]),(0,[56,58,60]),(1,list(range(25,46,2)))]
    with tempfile.TemporaryDirectory(dir=".") as folder:
        for src,exe in [("verify.cpp","verify"),("../separation/marked.cpp","marked")]:
            subprocess.run([os.environ.get("CXX","g++"),"-std=c++20","-O3","-o",os.path.join(folder,exe),src],check=True)
        with Pool(workers) as pool:
            pool.map(unmarked,[(m,i,folder) for m,knots in chains for i in knots],chunksize=1)
            pool.map(anchors,[(m,i,j,domain,folder) for m,knots in chains for i,j in zip(knots,knots[1:]) for domain in range(m+1)],chunksize=1)
    print("PASS for N=18, threshold 0.37, zero common neighbors on [-.18,-.08] and [.56,.60], one on [.25,.45]")

if __name__=="__main__":
    replay(int(sys.argv[1]) if len(sys.argv)>1 else 1)
