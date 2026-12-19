# LeanCode

The Lean code of the verification: the statement, the analytic part of the proof, the checkers
with their soundness theorems, and the modules that join the checks of the certificates to the
statements of the proof. The certificates on which the checkers run are the Lean modules of
[Certificates](../Certificates). The folder is the source directory of four Lake libraries; the
module `T18.Geometry` is the file `T18/Geometry.lean`. It contains 1,074 files with 109,931 lines.

The files of [T18](T18) are not divided into folders. The name of a file begins with the name of
its part of the proof, and the table lists the parts in the order of the proof. The sections are
those of [AnalyticArguments/analytic_arguments.pdf](../AnalyticArguments/analytic_arguments.pdf).

| Files | Contents |
| --- | --- |
| [T18/Basic.lean](T18/Basic.lean) | The definitions of the theorem in the form of the proof: configurations, the energy, the family `Thomson18.rings` of the two poles and four squares, congruence, the set of the symmetries, the sets of the labels in a supporting plane (`Thomson18.supportSets`), and decimal places (`Thomson18.StrictDigits`). |
| [T18/Theorem.lean](T18/Theorem.lean), [T18/Combined.lean](T18/Combined.lean), [T18/FullReduction.lean](T18/FullReduction.lean) | The theorem in the form of the proof, `Thomson18.thomson_eighteen`; its derivation `Thomson18.thomson_eighteen_of_checks` from the finite claims of the proof; and `Thomson18.Pending.localization`, the statement that every stationary configuration of energy at most $U=120.084467448$ lies near the candidate after a relabelling of its points (Proposition 9.3). The structure `Thomson18.Pending` was the list of the finite claims that were open while the proof was written; it has no field left. |
| [T18/Minimizer.lean](T18/Minimizer.lean), [T18/Stationary.lean](T18/Stationary.lean) | Existence of a minimizer on the compact set of the configurations whose points keep a distance, invariance of the energy under orthogonal transformations and relabellings, and the equations of equilibrium at a minimizer, from the variation of one point (`Thomson18.exists_minimizer`, `Thomson18.stationary_of_minimizes`). |
| `T18/Global…`, `T18/Trace…`, `T18/Trit…`, `T18/Span…` | Section 3: the addition formula for the Legendre polynomials of degree at most 24, by a comparison of integer coefficients (`Thomson18.Zonal.C01_coefficients`); the bound with Legendre polynomials on a box of chord lengths in integers (`Thomson18.Zonal.V05`), with the tables of Bernstein coefficients; the first part of the list of graphs; the transport of a checked price to other intervals. |
| `T18/Anchors…`, `T18/Marked…` | Section 4, two marked points: the bound $0.744$ for the inner products of a minimizer and the fourteen bands without a common neighbour (`Thomson18.Anchors.C02`); the three-point tests with a marked pair, which exclude the inner products in $[-0.18,0.60]$ for two points without a common neighbour and in $[0.25,0.45]$ for two points with one (`Thomson18.Marked.zero_gap`, `Thomson18.Marked.one_gap`). The files `Marked…` contain the reduction of the signed tests to polynomial inequalities on boxes and their checkers. |
| `T18/GraphBounds…` | Section 5: the crossing of two arcs (`Thomson18.Crossing.mixed_test`), the degrees of the vertices (`Thomson18.Crossing.Star.valence`), the Bernstein checkers of the polynomial inequalities in three inner products, and the intervals of the inner products that follow from the adjacency of a graph. |
| `T18/Drawing…`, `T18/CountFinish.lean`, `T18/MapCover.lean` | Sections 5 and 6: the drawing of the contact graph on the sphere with its rotation system, the facial triangles, the five inequalities for the numbers of edges, faces and vertices of degree four (`Thomson18.DrawingCounts.Triple.proved`), three-connectivity, the completion of the quadrilaterals to a triangulation, the contraction of an edge and the splitting of a vertex, and the theorem that the contact graph is covered by the traversal of the maps (`Thomson18.Cover.maps_via_embedding`). The files `DrawingEmbed…` contain the checker of the generation of the triangulations from the octahedron, order by order. |
| `T18/Delete…`, `T18/Frontier…` | Section 6, the deletion of the diagonals: the checkers of the deletion forest and of the walks through the deletions, with relabellings that are checked on the graph keys. [T18/DeleteCert.lean](T18/DeleteCert.lean) certifies a walk in pieces, and [T18/DeleteAll.lean](T18/DeleteAll.lean) contains the traversal `Thomson18.Deletion.Images.Final.traversal` (Certificate 6.4). |
| `T18/Histogram…`, `T18/Prices.lean` | Section 7: the nine inequalities in the numbers of pairs of each type, in the coarse form that the traversal uses and in the refined form (`Thomson18.Histogram.trial`, `Thomson18.Prices.histogram_bounds`). |
| `T18/Whole…`, `T18/Price…`, `T18/Factor…`, `T18/Family…`, `T18/Perm…`, `T18/Vector…`, `T18/D5…`, `T18/Prior…`, `T18/Cohort…`, `T18/Sweep…`, `T18/Swept…` | Section 7, the first pass on the list of the 2,612,771 graphs: the packed list with a tag for every graph, the check of the refined scores, and the whole-box tests of degree five and six. The tests of degree five reuse a factor for many graphs after a relabelling; their result is the theorem `Thomson18.Whole.Factor.Permute.Vector.Final.five` of the module `VectorFinal` of the certificates, and that of the tests of degree six is `Thomson18.FactorReplay.six`. |
| `T18/Tree…`, `T18/Leaf…`, `T18/Short…`, `T18/Compact…`, `T18/Search.lean` | Section 8: binary trees over the boxes of 153 chord intervals, their leaves, and the first subdivision of 3,433 graphs (`Thomson18.Faster.first_cut`). |
| `T18/Strong…`, `T18/Orbit…` | Section 8: the trees of the next 50 graphs on the strong domains, with subtrees that are removed by verified symmetries (`Thomson18.StrongPrice.Joined45.all_checked`). |
| `T18/Ordered…` | Section 8: the cuts with an extreme coordinate for two graphs, in 10 and 22 stages, and the checks of their leaves. Their result is the theorem `Thomson18.Ordered.closed_transport` of the module `OrderedClosed` of the certificates. |
| `T18/Labelled…`, `T18/Queue…` | Section 9: the five labelled polynomial comparisons and the partition of the last 70 graphs (`Thomson18.Labelled.final_verified`, `Thomson18.Queue.checked`). |
| [T18/Penalty.lean](T18/Penalty.lean), [T18/Centers.lean](T18/Centers.lean), `T18/Center…` | The proposition `Thomson18.Localization`, the radius of the ball that follows from it, and the comparison of the inner products of the candidate with the 153 centres (`Thomson18.Centers.ring_centers`). |
| `T18/Height…`, [T18/Candidate.lean](T18/Candidate.lean) | Section 10: interval arithmetic for the energy of the family as a function of the two heights, the unique minimum in a rectangle, and the candidate with its 90 and 100 decimal places (`Thomson18.existsUnique_candidate`). The candidate has less energy than $U$, so that there is a minimizer that is stationary and has at most this energy (`Thomson18.exists_competitive_minimizer`). |
| `T18/Gap…`, `T18/Matrix…`, [T18/LocalResult.lean](T18/LocalResult.lean) | Sections 10 and 11: the equations of equilibrium at the candidate from its symmetries (`Thomson18.Gap.stationary_rings`), the alignment of a configuration with the candidate by an orthogonal transformation, one inequality for each pair, the positive matrix of size 54 (`Thomson18.LocalMatrix.coercive`) and the quadratic gap (`Thomson18.Gap.local_gap`). |
| [T18/Equality.lean](T18/Equality.lean), [T18/Conclusion.lean](T18/Conclusion.lean) | Section 12: minimality and the case of equality from the localization and the gap (`Thomson18.optimal_of_gap`, `Thomson18.thomson_eighteen_of`). |
| [T18/Generators.lean](T18/Generators.lean), `T18/Geometry…` | Section 12: the rotoreflection and the reflection with their permutations of the labels, the symmetry group (`Thomson18.Geometry.motion_mem`, `Thomson18.Geometry.resolve_symmetry`) and the faces (`Thomson18.rings_pair_faces`, `Thomson18.rings_tri_faces`, `Thomson18.rings_large_faces`). These files use a table of the candidate with six decimal places, and no module of the certificates. |
| [CAP](CAP) | Checkers and soundness theorems that are not specific to eighteen points: packed arithmetic, interval arithmetic with balls, positive definiteness, the sign of a polynomial on an interval and on a box by Bernstein coefficients, finite enumerations, weighted sums of squares and the three-point bound. |
| [Packed.lean](Packed.lean) | Lemmas on a natural number that packs several numbers of 64 bits: extraction, linear combinations, and the test of several lower bounds by one mask (Section 13). |
| [CAPNumeral](CAPNumeral) | The notation `hex% "…"` for large natural numbers, and the notation `word64% "…"` for numbers that are written with 64 digits. They are elaborators that Lake compiles to native code; they only produce `Nat` literals, and the kernel checks every statement about them. |

The proof of the theorem in the form of the proof is `Thomson18.thomson_eighteen` in
[T18/Theorem.lean](T18/Theorem.lean): it applies `Thomson18.thomson_eighteen_of_checks`, which
joins the local result of [T18/LocalResult.lean](T18/LocalResult.lean) with
`Thomson18.Pending.localization`.
[Showcase_WithProofs.lean](../Showcase_WithProofs.lean) passes from it to the definitions of
[Showcase.lean](../Showcase.lean): the family, the energy and the congruence are the same objects
there under other names, the sixteen maps are the maps `Thomson18.Geometry.motion` of
[T18/GeometryFrame.lean](T18/GeometryFrame.lean), and a face is a set of `Thomson18.supportSets`.

A checker is a function with values in `Bool` that computes with natural numbers or integers. A
certificate is accepted by a theorem `check data = true := by decide +kernel`, which the Lean
kernel proves by evaluating the checker; the soundness theorem of the checker turns this into a
mathematical statement. No file uses `native_decide`, `sorry` or an additional axiom.

## Modules of two folders

The modules of [T18](T18) and the modules of [Certificates/T18](../Certificates/T18) have names
of the same form, `T18.…`, and they import each other: a file of this folder that joins checks
imports the modules with the data, and a module with data imports its checker from this folder.
The division is one of size. A module belongs to the certificates if it lies in one of their
folders, if it is at least 32 kB long, or if lines of at least 1,000 characters make up at least
half of it. So this folder also contains short modules that were written by programs, and its
checks of small tables. [lakefile.toml](../lakefile.toml) lists the modules of the certificates.

## The labels of the points

The files number the eighteen points from 0 to 17 in the order of the statement: the two poles,
then the squares at the heights $a$, $b$, $-b$ and $-a$. The files of the local comparison with
the 153 centres use a second order of the points, that of the certificates of the labelled
comparisons; the permutation `order` of [T18/CenterData.lean](T18/CenterData.lean) relates the
two.

## Names in the comments

The comments of the files use the following names.

| Name | Meaning |
| --- | --- |
| Section 1 to Section 11, §3.2 | The sections of an earlier form of the note [AnalyticArguments](../AnalyticArguments), which had no section for the theorem: Section $k$ of the comments is Section $k+1$ of the note. |
| D00, A01 to A16, V01 to V07, C01 to C16 | The steps of the plan of the formalization: the definitions, the analytic statements, the checkers and the finite claims. C01 is the addition formula, C02 and C03 are the two certificates of Section 4, C04 and C05 the three certificates of Section 5, C06 the nine inequalities of Section 7, C07 the traversal of the maps, C08 the first pass on the list of graphs, C09 to C11 the three kinds of trees of Section 8, C12 and C13 the labelled comparisons and the partition of the last 70 graphs, and C14 to C16 the three certificates of Sections 10 and 11. |
| the candidate, the rings | The configuration `Thomson18.rings a b` of the two poles and four squares, with heights in the intervals of the 90 decimal places. |
| contact, common neighbour | Two points are in contact if their inner product is at least `37/100`. A common neighbour of two points is in contact with both. |
| census, block, record, key, tag | The list of the 2,612,771 graphs (`Thomson18.Whole.census`), its parts of at most 4,096 graphs, a graph of the list, the 153 bits of its adjacencies, and the number that names the test which excludes the graph. |
| queue | The 70 graphs that remain after the first subdivision (`Thomson18.Queue.queue`). |
| generated modules | The modules of [Certificates](../Certificates). |
| `cap/…`, `tools/…`, `work/…`, `upstream/…` and other programs | The programs that computed the certificates and wrote the modules of [Certificates](../Certificates), and the folder with the proof of [Certificates/Reference](../Certificates/Reference). The programs are not part of this repository, and nothing in the verification depends on them. |
| Lean4CAP, `T17`, `Thomson17-Verify` | The library of [CAP](CAP), and the files of a verification for 17 points from which some files of the analytic part were made. |
