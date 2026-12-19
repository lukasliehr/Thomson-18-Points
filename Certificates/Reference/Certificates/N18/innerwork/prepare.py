"""Rebuild local copies of the original integer checker with portable numerical starts."""
import os
import shutil
import sys
import subprocess as sp
from pathlib import Path
src = Path(os.environ["STUDY_ROOT"]) / "zonal"
starts = [float.fromhex(t) for t in Path(__file__).with_name("starts.txt").read_text().split()]
assert len(starts)==342 and all(abs(x)<6 for x in starts)
for name in ("fast16.cpp","minimum16.cpp"):
    shutil.copyfile(src/name,name)
for degree in (5,6):
    sp.run([sys.executable,'-B',str(src/'prepare.py'),'18',str(degree),'fast'],check=True)
    name = f"lib18_{degree}_fast"
    file = Path(name+'.cpp')
    old = "normal_distribution<double> z;"
    new = "static constexpr double sample[]={" + ",".join(x.hex() for x in starts) + "};"
    new += """int draw=0;
        auto z=[&](mt19937 &r){
            if(seed==901) return sample[draw++];
            return (int(r()>>8)-8388608)*0x1.bbp-23;
        };"""
    s=file.read_text()
    assert s.count(old)==1
    file.write_text(s.replace(old,new))
    sp.run(['g++','-O3','-ffp-contract=off','-fno-fast-math','-std=c++20','-funroll-loops',
            '-fPIC','-shared',name+'.cpp','-o',name+'.so'],check=True)
