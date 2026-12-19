# AnalyticArguments

The arguments of the proof.

| File | Contents |
| --- | --- |
| [analytic_arguments.pdf](analytic_arguments.pdf), [analytic_arguments.tex](analytic_arguments.tex) | The proof in the form that Lean verifies: the theorem, the statements that Lean takes from the certificates, and the arguments that lead from these statements to the theorem, with the names of their Lean theorems. |

The proof has two halves, which meet in a small ball of inner products around one configuration.
Both rest on certificates and on analytic arguments.

* Sections 1 and 2 state the theorem and the conventions for the finite claims of the proof, which
  the note calls certificates. A minimizer exists and satisfies the equations of equilibrium.
* Section 3 contains the identities for points on the sphere: the addition formula for the
  Legendre polynomials, the positive semidefinite forms at a root, the use of the equations of
  equilibrium in them, and the tests for the sign of a polynomial. The Lean files are those with
  names `Global…` in [LeanCode/T18](../LeanCode/T18) and the files of
  [LeanCode/CAP](../LeanCode/CAP).
* Section 4 treats two marked points. It gives the bound $0.744$ for the inner products of a
  minimizer and excludes an interval of inner products for two points with no common neighbour
  and for two points with one. The Lean files are those with names `Anchors…` and `Marked…`.
* Section 5 proves that the arcs between points in contact do not cross, that every point has
  between four and six neighbours, and that the contact graph is a connected map on the sphere
  with 43 to 48 edges whose faces are triangles and quadrilaterals. The Lean files are those with
  names `GraphBounds…` and `Drawing…`.
* Section 6 proves that the contact graph is three-connected, completes it to a triangulation by
  at most five diagonals, and obtains every such triangulation from the octahedron by splittings
  of vertices. A finite traversal then shows that the contact graph of every minimizer is, with
  some numbering of the points, one of 2,612,771 graphs of a list. The Lean files are those with
  names `Drawing…` and `Delete…`, and the theorem of the traversal is
  `Thomson18.Deletion.Images.Final.traversal` in
  [LeanCode/T18/DeleteAll.lean](../LeanCode/T18/DeleteAll.lean).
* Section 7 excludes all but 3,503 graphs of the list: by nine inequalities in the numbers of the
  pairs of each type, and by a bound with five or six Legendre polynomials on the box of a graph.
  The Lean files are those with names `Histogram…`, `Whole…`, `Price…`, `Factor…`, `Family…`,
  `Perm…` and `Vector…`.
* Section 8 subdivides the boxes of the graphs that remain, by binary trees and, for two graphs,
  by cuts with an extreme coordinate under the symmetries of a box. The Lean files are those with
  names `Tree…`, `Leaf…`, `Strong…` and `Ordered…`.
* Section 9 contains five polynomial comparisons with labelled points. Four of them exclude the
  boxes that are left, and the fifth bounds the energy minus a quadratic penalty from below on the
  boxes of the last fifteen graphs. This places every minimizer in a ball around the candidate
  after a relabelling of its points. The Lean files are those with names `Labelled…` and
  `Queue…`, and the theorem is `Thomson18.Pending.localization` in
  [LeanCode/T18/FullReduction.lean](../LeanCode/T18/FullReduction.lean).
* Sections 10 and 11 prove the comparison near the candidate. The candidate is the critical point
  of the energy of the family as a function of the two heights, which gives the 90 decimal places
  of the heights and the 100 decimal places of the energy; its symmetries show that it is a
  critical point among all configurations. A configuration of the ball is aligned with the
  candidate by an orthogonal transformation, and one positive matrix of size 54 gives a quadratic
  gap for the energy. The Lean files are those with names `Height…`, `Gap…` and `Matrix…` and
  [Candidate.lean](../LeanCode/T18/Candidate.lean).
* Section 12 joins the two halves and proves that the symmetry group of the minimizer is the
  group $D_{4d}$ and that its convex hull is a polyhedron with 48 edges and 32 triangular faces.
  The last two statements hold for every configuration $X(a,b)$ whose heights have the 90 decimal
  places of the theorem: finitely many inequalities for a table of rounded coordinates decide
  them. The Lean files are [Equality.lean](../LeanCode/T18/Equality.lean) and those with names
  `Geometry…`.
* Section 13 lists the parts of the proof in Lean.

The note writes $A$ and $B$ for the two heights, which are `a` and `b` in
[Showcase.lean](../Showcase.lean), because it needs the letters $a$ and $b$ for two constants of
the proof. It numbers the eighteen points from 0 to 17, as the Lean files do. The paragraphs of
the note that are headed *Finite verification* describe the checks with the files of the proof
in [Certificates/Reference](../Certificates/Reference), which does not use Lean.
