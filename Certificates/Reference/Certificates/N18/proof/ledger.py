"""Finite case accounting, after the independent arithmetic replays pass."""
import csv,hashlib,json
from pathlib import Path
if not __debug__: raise RuntimeError('Assertions required')
dom=json.loads(Path('N18/domains.json').read_text())
records=dom['cases']; candidate=dom['candidate']
queue=list(csv.DictReader(Path('zonal/n18-queue.csv').open(newline='')))
expected={r['id']:r['graph6'] for r in queue}
assert len(expected)==len(queue)==len(records)==70 and len(set(expected.values()))==70
assert {k:v['key'] for k,v in records.items()}==expected
assert all(hashlib.sha256(v.encode('ascii')).hexdigest()[:16]==k for k,v in expected.items())
assert candidate=='53584c2eb9183d90'
large=list(csv.DictReader(Path('N18/alternatives/trees.csv').open(newline='')))
assert len({r['id'] for r in large})==len(large)
assert all(expected[r['id']]==r['graph6'] and r['family']==records[r['id']]['family'] for r in large)
trees={r['id'] for r in large if r['family']!='deletion'}
common={k for k,v in records.items() if v['family'] in ('candidate','deletion')}
solo={'7ec43f949b6be987','e2a918d7b6f87440','732feb0c92ab30d1'}
joint={next(k for k in expected if k.startswith(prefix)) for prefix in ('4aef','80fe')}
assert all(sum(k.startswith(p) for k in expected)==1 for p in ('4aef','80fe'))
assert (len(trees),len(common),len(solo),len(joint))==(50,15,3,2)
assert (trees|common|solo|joint)==set(expected)
for key in sorted(expected):
    route=('candidate' if key==candidate else 'deletion' if key in common else
           'tree' if key in trees else 'whole box' if key in solo else 'marked box')
    print(key,expected[key],route)
print('PASS: 70 = 50 subdivided + 3 whole boxes + 2 marked + 14 deletions + 1 candidate')
