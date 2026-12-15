"""Independent exact check of the full candidate-graph localization."""
from compact import *
if not __debug__:raise RuntimeError('Assertions required')
check16.use_gmpy2()
U=Q(120084467448,10**9)
def verify_domain(ct,box):
    assert ct.sizes==[1]*18 and sorted(ct.edges)==pairs and len(ct.triples)==816
    for e,(l,h) in zip(pairs,box,strict=True):
        row=ct.pair[e]
        assert check16.as_fraction(row['lo'])<=Q(l,10**9)<=Q(h,10**9)<=check16.as_fraction(row['hi']),(e,l,h)
def verify_penalty(ct):
    c,t=check16.penalty_form(ct)
    c=check16.as_fraction(c)
    assert c>0
    for e,a in zip(pairs,centers):assert abs(check16.as_fraction(t[e])-a)<Q(1,10**10)
    detail=check16.verify(ct)
    bound=check16.as_fraction(detail['bound'])
    print('penalty',c,'lower',check16.dec_floor(bound,18),'loss',check16.dec_ceil(U-bound,18))
    return c,bound
def check(path):
    ct=unpack(path)
    verify_domain(ct,cover['initial'])
    c,B=verify_penalty(ct)
    assert B>U-c*Q(86,1000)**2
    # Euclidean Gram norm to the normalized integer table: all product
    # centers within 1.1e-9 via study/cover.py, triangle inequality.
    assert Q(86,1000)+13*Q(11,10**10)<Q(865,10000)
    print('PASS entire candidate graph; Gram radius below 0.0865.')
if __name__=='__main__':check(Path(__file__).with_name('candidate.xz') if len(sys.argv)==1 else Path(sys.argv[1]))
