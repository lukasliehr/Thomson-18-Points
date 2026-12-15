"""Verify stagewise interval contractions and the plain SOS certificate on both remainders."""
from pathlib import Path
import json,sys,os
from fractions import Fraction as Q
import check16,compact
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'outerwork'))
import verify_fixed
stages={'4aef':10,'80fe':22}
if not __debug__:raise RuntimeError('Assertions required')
def verify(path,folder=None):
    check16.use_gmpy2()
    ct=compact.unpack(path)
    assert ct.sizes==[1]*18 and sorted(ct.edges)==compact.pairs
    assert all(not any(row['extra']) for row in ct.pair.values())
    boxes=verify_fixed.checked_boxes(stages,folder)
    ids=[]
    for tag in stages:
        key,=[k for k in verify_fixed.d['cases'] if k.startswith(tag)]
        ids.append(key)
        for e,(l,h) in zip(compact.pairs,boxes[tag],strict=True):
            p=ct.pair[e]
            assert p['lo']<=Q(l,10**9)<Q(h,10**9)<=p['hi'],(e,l,h,p['lo'],p['hi'])
    bound=check16.as_fraction(check16.verify(ct)['bound'])
    print('Lower bound on terminal boxes',check16.dec_floor(bound,18),flush=True)
    assert bound>Q(120084467448,10**9)
    print('PASS two marked flip graphs',*ids,flush=True)
    return set(ids)
if __name__=='__main__':verify(Path(sys.argv[1]) if len(sys.argv)>1 else HERE/'flip.xz',os.environ.get('FIXED_FOLDER'))
