# Guide to the finite checks

The [proof](../AnalyticArguments/PROOF.md) uses paths relative to this directory. The [root launcher](../check.sh) checks [SHA256SUMS](SHA256SUMS) and calls the programs below. Use the launcher for a full replay. Some upstream files retain the original problem size in their names or comments. The eighteen-point drivers supply the dimensions and verify the data used here.

## Starting data

| File | Meaning |
|:---|:---|
| [N18/reference.txt](N18/reference.txt) | Eighteen integer triples. Normalize each row to obtain the reference configuration. |
| [N18/points.txt](N18/points.txt) | A decimal trial configuration for a separate energy upper bound |
| [N18/graph.json](N18/graph.json) | Adjacency, permutations, orbits, poles, rings and phases of the reference graph |
| [N18/cover.json](N18/cover.json) | Pair order, rounded centers, orbit data and ordered cut directions |
| [N18/domains.json](N18/domains.json) | Explicit permutations and all 153 product intervals for each of the 70 final graphs |

## Proof dependencies

| Sections | Check | Entry points |
|:---|:---|:---|
| 1–2 | Separation and the central common-neighbor interval | [separation](separation/check.py) |
| 3–5 | Marked and unmarked three-point inequalities | [threepoint](threepoint/replay.py), [marked](separation/marked.py) |
| 6–9 | Mixed crossing, degrees, face counts and angle inequalities | [front.py](N18/proof/front.py), [cross](cross/verify.py), [valence](valence/check_degree.py), [counts](counts/verify.py), [geometry](geometry/gram.py) |
| 10–11 | Coverage by map generation, exact adjacency matching and reusable pair tables | [maps](N18/maps/run.sh), [histograms](N18/proof/histograms.sh), [pair tables](special/verify_hist.py) |
| 11–12 | Compact first pass by rank and Legendre estimates | [innerwork](N18/innerwork/replay.sh) |
| 12–13 | Alternative whole-graph calculation from stored factors | [direct.py](N18/proof/direct.py), [direct.cpp](N18/proof/direct.cpp) |
| 13 | Three families of subdivision trees | [streams](N18/proof/streams.py), [alternatives](N18/alternatives/replay.py), [ordered cuts](N18/outerwork/verify_fixed.py) |
| 14 | Labelled three-point comparisons | [whole boxes](N18/typed/verify.py), [two terminal boxes](N18/bridge/flip.py), [joint penalty](N18/bridge/deletion.py) |
| 15–17 | Local comparison, exact symmetry and convex hull | [local.py](study/local.py), [graph.py](study/graph.py), [front.py](N18/proof/front.py) |
| 18 | Independent calculation of the two heights and energy | [rings.py](N18/proof/rings.py) |

The two [supplementary audits](N18/audit/) check the crossing multiplicities, angular margins, exact band joins, positive blocks, arithmetic ranges, degree shares and polynomial support lines. The direct route uses stored Legendre factors for the first pass. It runs the small support-line audit as an extra check.

## Tracking the cases

[The compressed records](N18/proof/graphs.xz) reconstruct twelve graph6 inputs. The [two manifests](census/) preserve their order and content. The map enumeration starts from the octahedron and checks coverage instead of assuming that a list is exhaustive. The graph6 records are 27 bytes followed by a line feed.

The two first-pass methods agree on [six lists](zonal/hist/) totaling 3,503 graphs. The subsequent [queue](zonal/n18-queue.csv) contains 70 labels. The [partition checker](N18/proof/ledger.py) matches the graph6 strings with the domains and exclusions. See [the final accounting](../Verification/README.md).

The large-tree [ledger](N18/alternatives/trees.csv) retains nine redundant deletion cases. Verification deliberately selects the other 50 entries. The fourteen pure deletions and the candidate all use [one comparison](N18/bridge/deletion.xz). The compressed files in this checkout suffice for compact reconstruction. The [witness release](../Witnesses/README.md) supplies the alternative complete factor streams.

The two small logs under [zonal](zonal/) are inputs to replay. Transcripts for human review live in [Verification](../Verification/).
