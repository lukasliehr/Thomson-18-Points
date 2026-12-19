# Certificates

The computational part of the proof consists of the statements of the table below; they are stated
in [AnalyticArguments/analytic_arguments.pdf](../AnalyticArguments/analytic_arguments.pdf), in the
sections that the table names. Each of them is established by certificates: exact data on which
the Lean kernel evaluates a checker. The checkers and the theorems that derive a mathematical
statement from an accepted check are in [LeanCode](../LeanCode). This folder holds the data:
22,700 Lean modules. All but one of them are the files of [T18](T18), with module names of the
form `T18.…`: the module `T18.DeleteSeg.S000` is the file `T18/DeleteSeg/S000.lean`.

| Modules of [T18](T18) | Statement | Modules | Main theorems |
| --- | --- | ---: | --- |
| `Anchors…`, `Marked…`, `GraphBoundsMarked…` | Two marked points: the inner products of a minimizer are below $0.744$; two points without a common neighbour have an inner product below $-0.18$ or above $0.60$, and two points with one common neighbour have an inner product below $0.25$ or above $0.45$ (Section 4) | 72 | `Thomson18.Anchors.C02`, `Thomson18.Marked.zero_gap`, `Thomson18.Marked.one_gap` |
| the other modules `GraphBounds…`, `DrawingCount…` | Two arcs between points in contact do not cross; every point has between four and six neighbours; five inequalities for the numbers of the edges, of the triangles and of the points with four neighbours (Section 5) | 61 | `Thomson18.Crossing.mixed_test`, `Thomson18.Crossing.Star.valence`, `Thomson18.DrawingCounts.Triple.proved` |
| `DrawingEmbed…` | The generation of the triangulations of the sphere from the octahedron by splittings of vertices, order by order up to 18 points: 158,428 triangulations with 17 points and 421,525 with 18 points (Section 6) | 146 | `Thomson18.Generation.Through16.reached`, `Thomson18.Generation.Layer18.reached` |
| [DeleteSeg](T18/DeleteSeg), [DeleteFall](T18/DeleteFall), [DeleteHeavy](T18/DeleteHeavy), [DeleteAlign](T18/DeleteAlign), [DeleteDone](T18/DeleteDone), [DeleteGroup](T18/DeleteGroup), `Delete…`, `Frontier…` | The deletion of at most five diagonals from each of the 421,525 triangulations: every graph that is reached is excluded by one of nine inequalities, or it is one of the 2,612,771 graphs of the list after a relabelling, or it is separated by two of its points (Certificate 6.4) | 11,434 | `Thomson18.Deletion.Images.Final.traversal` |
| `Histogram…` | The nine inequalities in the numbers of the pairs of each type (Section 7) | 63 | `Thomson18.Histogram.Complete.checks` |
| [WholeParts](T18/WholeParts), [PriceDispatch](T18/PriceDispatch), [PriceParts](T18/PriceParts), `Whole…`, `Price…` | The list of the 2,612,771 graphs in 89 parts, with the test that excludes each graph, and the 266,954 graphs that a refined form of the nine inequalities excludes (Section 7) | 189 | `Thomson18.Whole.dispatch`, `Thomson18.PriceCore.complete` |
| [OrderedJobs](T18/OrderedJobs), [OrderedReceipts](T18/OrderedReceipts), [PriorReceipts](T18/PriorReceipts), [DirectJobs](T18/DirectJobs), [VectorJobs](T18/VectorJobs), [Sweep](T18/Sweep), [ExtraFamilies](T18/ExtraFamilies), `Global…`, `Factor…`, `Family…`, `Perm…`, `Vector…`, `D5…`, `Cohort…`, `Span…` | The bound with five or six Legendre polynomials on the whole box of a graph: 2,341,426 graphs with five and 891 graphs with six (Section 7) | 8,833 | `Thomson18.Whole.Factor.Permute.Vector.Final.five`, `Thomson18.FactorReplay.six` |
| [TreeParts](T18/TreeParts), [LeafJobs](T18/LeafJobs), `Tree…`, `Leaf…`, `Short…`, `Compact…` | Subdivisions of the boxes of 3,433 of the 3,503 graphs that remain (Certificate 8.2) | 254 | `Thomson18.Faster.first_cut` |
| [StrongJobs](T18/StrongJobs), [StrongInputs](T18/StrongInputs), [StrongShape](T18/StrongShape), `Strong…`, `Orbit…` | Subdivisions of the boxes of 50 of the 70 graphs that remain then (Certificate 8.2) | 1,291 | `Thomson18.StrongPrice.Joined45.all_checked` |
| [OrderedParts](T18/OrderedParts), `Ordered…` | Cuts with an extreme coordinate for two graphs, in 10 and 22 stages (Certificate 8.4) | 297 | `Thomson18.Ordered.closed_transport` |
| `Labelled…`, `Queue…` | Five labelled polynomial comparisons: they exclude three graphs and the two boxes that the cuts leave, and for the last fifteen graphs they bound the energy minus a quadratic penalty from below (Certificate 9.2 and Proposition 9.3) | 56 | `Thomson18.Labelled.final_verified`, `Thomson18.Queue.checked` |
| `HeightData`, `MatrixData`, `MatrixProposal` | The enclosures of the energy of the family and of its derivatives as functions of the two heights, and the factor of the positive matrix of size 54 (Certificates 10.1 and 11.2) | 3 | `Thomson18.existsUnique_candidate`, `Thomson18.LocalMatrix.coercive` |

The table counts the modules of this folder only. The theorems that it names are stated in
files of [LeanCode/T18](../LeanCode/T18), with three exceptions: the two theorems of the
generation are stated in the modules `DrawingEmbedThrough16` and `DrawingEmbedLayer18` of this
folder, `Thomson18.Whole.Factor.Permute.Vector.Final.five` in its module `VectorFinal`, and
`Thomson18.Ordered.closed_transport` in its module `OrderedClosed`. All of them are joined in
[LeanCode/T18/FullReduction.lean](../LeanCode/T18/FullReduction.lean). The module
[PackedFixture.lean.xz](PackedFixture.lean.xz), which is the module `PackedFixture`, contains the
packed tables of the first graph of the list. Two points are *in contact* if their inner product
is at least $37/100$, and the *box* of a graph prescribes an interval for each of the 153 inner
products of a configuration with this graph of contacts.

## Compressed modules and modules that are stored as they are

A module of this folder contains natural numbers in hexadecimal notation (`hex% "…"`) or in
decimal notation, a few definitions that arrange them, and theorems of the form
`check data = true := by decide +kernel`: the Lean kernel evaluates the checker on the data. Some
modules contain data only, and others apply the soundness theorems of the library to the checks
of several modules.

There are 17,687 modules with 5.2 GB of source that are stored compressed, as `<name>.lean.xz`
(1.3 GB in total): all modules that are single files of [T18](T18), the module `PackedFixture`,
and all modules of the folders `DeleteHeavy`, `DeleteSeg`, `DirectJobs`, `ExtraFamilies`,
`LeafJobs`, `OrderedJobs`, `OrderedParts`, `PriceDispatch`, `PriceParts`, `StrongInputs`,
`StrongJobs`, `Sweep`, `TreeParts`, `VectorJobs` and `WholeParts`. The 5,013 modules of the
folders `DeleteAlign`, `DeleteDone`, `DeleteFall`, `DeleteGroup`, `OrderedReceipts`,
`PriorReceipts` and `StrongShape` are short, and they are stored as they are.

Every Lean file below this folder, outside [Reference](Reference), is a module of the Lake library
`Certificates`. All of them were written by programs. The programs are not part of this
repository, and nothing in the verification depends on them: Lean checks the modules as they are.
The files to read are those of [LeanCode/T18](../LeanCode/T18); start with
[Theorem.lean](../LeanCode/T18/Theorem.lean),
[FullReduction.lean](../LeanCode/T18/FullReduction.lean) and
[DeleteAll.lean](../LeanCode/T18/DeleteAll.lean).

## Unpacking

Lean needs the compressed modules as `.lean` files. From the root of the repository:

```sh
python3 Certificates/unpack.py
```

This writes `<name>.lean` next to every `<name>.lean.xz` (5.2 GB) and then compares all 22,700
modules with [MANIFEST.sha256](MANIFEST.sha256), which lists the SHA-256 of every module in its
unpacked form. The program needs Python 3 only. Without Python the same is done by

```sh
find Certificates -name '*.lean.xz' -exec xz -dk {} +
```

and, on Linux, the comparison by `cd Certificates && sha256sum --quiet -c MANIFEST.sha256`.
`python3 Certificates/unpack.py --clean` removes the unpacked files again.

## The proof that does not use Lean

[Reference](Reference) is a copy of the verification package of a second computer-assisted proof
of the theorem, without changes. Its programs, in Python and C++, verify their own certificates.
The Lean modules do not read this folder, and the Lean proof does not depend on it; it was
developed from that proof, with a smaller first pass on the list of graphs and another argument
near the minimizer. The file [Reference/README.md](Reference/README.md) describes the package,
[Reference/AnalyticArguments/PROOF.md](Reference/AnalyticArguments/PROOF.md) contains its
argument, and [Reference/VERIFY.md](Reference/VERIFY.md) describes the verification
(`WORKERS=8 bash check.sh` in the folder `Reference`, with Python 3.12, python-flint, gmpy2 and
g++). The paths in the files of the package are relative to `Reference`. The package refers to
four files with further certificates that are assets of the release `v1.0.0` of this repository;
[Reference/Witnesses/README.md](Reference/Witnesses/README.md) describes them. Its list of
checksums [Reference/Certificates/SHA256SUMS](Reference/Certificates/SHA256SUMS) covers its
certificates.
