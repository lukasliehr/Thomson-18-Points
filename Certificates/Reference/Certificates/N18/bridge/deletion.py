"""One penalized bound covers the candidate and the fourteen pure deletions."""
from check import *
from config import case
def verify(file=Path(__file__).with_name('deletion.xz')):
    d=json.loads((case/'domains.json').read_text())
    assert d['pairs']==cover['pairs'] and d['unit']==cover['unit']==10**9
    ct=unpack(file)
    verify_domain(ct,cover['initial'])
    hit=[]
    for key,rec in d['cases'].items():
        if rec['family'] in ('deletion','candidate'):
            verify_domain(ct,rec['box'])
            hit.append(key)
            if rec['family']=='deletion':
                i=pairs.index((0,6))
                assert rec['box'][i][1]<=370000000 and centers[i]>Q(4558,10000)
    assert len(hit)==15
    c,B=verify_penalty(ct)
    assert c==Q(1,5000) and B>U-c*Q(31,1000)**2
    # Euclidean norm to g(P*) < .0311 by cover.py and study/local.py
    assert Q(31,1000)+13*Q(12,10**10)<Q(311,10000)<Q(865,10000)
    print('PASS 14 alternatives excluded, candidate localized within 0.0311. Keys',*sorted(hit))
    return set(hit)
if __name__=='__main__':verify(*sys.argv[1:])
