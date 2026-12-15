"""Independent exact replay for whole-box labelled graph exclusions."""
import argparse, gzip, hashlib, itertools, json, lzma, os, sys
from pathlib import Path
from fractions import Fraction as Q

HERE=Path(__file__).resolve().parent
DATA=Path(os.environ.get("N18_DATA", HERE.parent))
sys.path[:0]=[str(HERE),str(HERE.parent/'bridge')]
import check16

if not __debug__: raise RuntimeError('Assertions must be enabled')
U=Q(120084467448,10**9)
PAIRS=list(itertools.combinations(range(18),2))
def verify(key,path,domain=None):
    if domain is None: domain=json.loads((DATA/'domains.json').read_text())
    assert domain['unit']==10**9 and domain['pairs']==list(map(list,PAIRS))
    assert key in domain['cases'] and key!=domain['candidate']
    case=domain['cases'][key]
    assert hashlib.sha256(case['key'].encode()).hexdigest()[:16]==key
    return verify_box(key,path,case['box'])

def verify_box(key,path,box):
    """Prove the energy bound on exactly the supplied box. Its coverage is separate."""
    assert len(box)==153 and all(type(v) is int for pair in box for v in pair)
    raw=Path(path).read_bytes()
    if Path(path).suffix==".xz":
        import compact
        cert=check16.Cert(compact.expand(json.loads(lzma.decompress(raw))))
    else: cert=check16.Cert(json.loads(gzip.decompress(raw)))
    assert cert.N==18 and cert.sizes==[1]*18 and cert.edges==PAIRS
    for e,(lo,hi) in zip(PAIRS,box,strict=True):
        p=cert.pair[e]
        assert p['lo']<=Q(lo,10**9)<=Q(hi,10**9)<=p['hi']
        assert not any(p['extra'])
    q=check16.as_fraction(check16.verify(cert)['bound'])
    assert q>U, (key,check16.dec_floor(q))
    print(key,'PASS',check16.dec_floor(q,18),'gap >=',check16.dec_floor(q-U,18),
          'sha256',hashlib.sha256(raw).hexdigest(),flush=True)
    return q

def replay():
    """Verify every noncandidate triangulation among the remaining graphs."""
    domain=json.loads((DATA/'domains.json').read_text())
    proofs=json.loads((HERE/'proofs.json').read_text())
    triangulations=set()
    for key,case in domain['cases'].items():
        s=case['key']
        assert len(s)==27 and s[0]=='Q' and all(63<=ord(c)<=126 for c in s)
        assert ((ord(s[-1])-63)&7)==0
        if sum((ord(c)-63).bit_count() for c in s[1:])==48:
            triangulations.add(key)
    assert domain['candidate'] in triangulations
    triangulations.remove(domain['candidate'])
    assert len(triangulations)==3 and set(proofs)==triangulations
    check16.use_gmpy2()
    for key,name in proofs.items():
        verify(key,HERE/name,domain)
    return triangulations

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('items',nargs='*',help='graph-id=path')
    args=parser.parse_args()
    pairs=[s.split('=',1) for s in args.items]
    if not pairs:
        replay()
        return
    assert pairs and len(set(k for k,_ in pairs))==len(pairs)
    check16.use_gmpy2()
    for key,path in pairs: verify(key,path)

if __name__=='__main__': main()
