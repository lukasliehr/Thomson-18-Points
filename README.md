# The Thomson problem for 18 points

> This repository is part of the ongoing project **Lean Verification and Computer-Assisted Proofs in Geometry**, led by Henry Cohn, Javier Gómez-Serrano, Liudmyla Kryvonos, Lukas Liehr, and Mitchell A. Taylor. The project homepage [lean-geometry.com](https://lean-geometry.com) provides links to various other repositories associated with the project.

This repository contains a Lean 4 formalization of the solution of the Thomson problem for
$N=18$ points on the sphere $S^2$. The main theorem says that the Coulomb energy has a minimizer,
that the minimizer is unique up to orthogonal transformations and relabelling of the points, that
it consists of the two poles and of four squares in parallel planes, each of them rotated by
$\pi/4$ against the next, that its symmetry group is the group $D_{4d}$ of order 16, that its
convex hull is a polyhedron with 48 edges and 32 triangular faces, and where it lies: the heights
of the squares are given up to $10^{-90}$ and the minimal energy up to $10^{-100}$.

Two parts of the theorem describe the shape of the minimizer. The first is its symmetry group
$D_{4d}$, which consists of sixteen orthogonal transformations: the identity, the rotations by
$\pi/2$, $\pi$ and $3\pi/2$ about the axis through the two poles, four rotoreflections (a rotation
by an odd multiple of $\pi/4$ about this axis followed by the reflection in the plane of the
equator), the reflections in four planes through the axis, and the rotations by $\pi$ about four
axes in the plane of the equator. These sixteen map the minimizer onto itself, and no other
orthogonal transformation does. The two poles are one orbit of the group, the eight points of the
squares at the heights $\pm a$ are a second one, and the eight points of the squares at the
heights $\pm b$ are a third one. The second part is the polyhedron: the points are the vertices
of a convex polyhedron with 48 edges and 32 faces, all of which are triangles, and the theorem
lists the edges and the faces. The two poles have four neighbours, the points at the heights
$\pm a$ have six and the points at the heights $\pm b$ have five. The Lean code proves one more
statement, which is not part of the main theorem: the edges join the pairs of points whose inner
product lies between $0.4558$ and $0.6752$, an angular distance of 47° to 63°, and every other
pair has an inner product below $0.2035$ and is more than 78° apart.

![The minimizer for 18 points on the unit sphere, rotating about the axis through its two poles.](Visualization/thomson-18-minimizer.svg)

## Preliminaries

For a configuration $Y=(y_1,\ldots,y_{18})$ of distinct points on $S^2$ let

```math
E(Y)=\sum_{1\le i\lt j\le 18}\frac{1}{\lVert y_i-y_j\rVert}.
```

For real numbers $a,b$ with $|a|\le1$ and $|b|\le1$ let $X(a,b)=(x_1,\ldots,x_{18})$ be the
following eighteen points of $\mathbb{R}^3$, where

```math
r=\sqrt{1-a^2},\qquad s=\sqrt{\frac{1-b^2}{2}},\qquad t=\sqrt{1-b^2},\qquad q=\sqrt{\frac{1-a^2}{2}}:
```

row $i$ of the table contains the three coordinates of the point $x_i$.

```math
X(a,b)=\left(\begin{array}{rrr}
0 & 0 & 1\\
0 & 0 & -1\\
r & 0 & a\\
0 & r & a\\
-r & 0 & a\\
0 & -r & a\\
s & s & b\\
-s & s & b\\
-s & -s & b\\
s & -s & b\\
t & 0 & -b\\
0 & t & -b\\
-t & 0 & -b\\
0 & -t & -b\\
q & q & -a\\
-q & q & -a\\
-q & -q & -a\\
q & -q & -a
\end{array}\right)
```

The first two points are the poles. The other sixteen are the corners of four squares in the
planes at the heights $a$, $b$, $-b$ and $-a$. The squares at the heights $a$ and $-b$ have their
corners in the directions $(\pm1,0)$ and $(0,\pm1)$ of the plane, and the squares at the heights
$b$ and $-a$ are rotated by $\pi/4$ against them. Let $S$ be the rotation by $\pi/4$ about the
axis through the poles followed by the reflection in the plane of the equator, and let $M$ be the
reflection in the plane through the poles and the point $(1,0,0)$:

```math
S(p_1,p_2,p_3)=\left(\frac{p_1-p_2}{\sqrt2},\ \frac{p_1+p_2}{\sqrt2},\ -p_3\right),\qquad
M(p_1,p_2,p_3)=(p_1,\,-p_2,\,p_3).
```

The sixteen maps $S^kM^m$ with $k=0,\ldots,7$ and $m=0,1$ are the orthogonal transformations of
the first paragraph: $S^k$ is a rotation about the axis for even $k$ and a rotoreflection for odd
$k$, and $S^kM$ is a reflection in a plane through the axis for even $k$ and a rotation by $\pi$
about an axis in the plane of the equator for odd $k$. Let

```math
\begin{aligned}
a_0&=0.675147168450299624849663852419670019158890846\\
&\qquad\,\,\,107568140591326686466757355836231154481285087,\\
b_0&=0.203410424343164995954981158919754598129978946\\
&\qquad\,\,\,013988007288443337501338158472157597407654700,\\
E_0&=120.08446744749231864308798638022609877628093418737290\\
&\qquad\,\,\,\,\,\,\,40434494099583336579326092259505532346126945306232.
\end{aligned}
```

The two lines of digits of each of the three numbers are one number, with 90 decimal places for
$a_0$ and $b_0$ and with 100 decimal places for $E_0$.

## Formalized theorem

**Theorem.** There exist real numbers $a,b$ with $|a-a_0|\le10^{-90}$ and $|b-b_0|\le10^{-90}$
such that the configuration $X=X(a,b)$ has the following properties:

1. $X$ consists of 18 distinct points of $S^2$. Every configuration $Y$ of 18 distinct points on
   $S^2$ satisfies $E(Y)\ge E(X)$, with equality if and only if $Y$ arises from $X$ by an
   orthogonal transformation and a relabelling of the points.
2. The symmetry group of $X$ is the group $D_{4d}$: the sixteen maps $S^kM^m$ map the set
   $\lbrace x_1,\ldots,x_{18}\rbrace$ onto itself, and they are the only orthogonal
   transformations of $\mathbb{R}^3$ with this property.
3. The convex hull of $X$ is a polyhedron with 18 vertices, 48 edges and 32 triangular faces. Its
   faces are the triangles with the corners $x_i,x_j,x_k$ for the 32 triples $(i,j,k)$ below, and
   its edges are the 48 sides of these triangles. Precisely: if a plane has all points of $X$ on
   one side and contains at least one of them, then the points of $X$ in the plane are a single
   point, or the two end points of an edge, or the three corners of a face; and every point, every
   edge and every face arises from such a plane.
4. The minimal energy satisfies $E_0\lt E(X)\lt E_0+10^{-100}$.

The 32 triples of the faces are

```math
\begin{gathered}
(1,3,4),\ (1,3,6),\ (1,4,5),\ (1,5,6),\ (2,15,16),\ (2,15,18),\ (2,16,17),\\
(2,17,18),\ (3,4,7),\ (3,6,10),\ (3,7,11),\ (3,10,11),\ (4,5,8),\ (4,7,12),\\
(4,8,12),\ (5,6,9),\ (5,8,13),\ (5,9,13),\ (6,9,14),\ (6,10,14),\ (7,11,15),\\
(7,12,15),\ (8,12,16),\ (8,13,16),\ (9,13,17),\ (9,14,17),\ (10,11,18),\ (10,14,18),\\
(11,15,18),\ (12,15,16),\ (13,16,17),\ (14,17,18).
\end{gathered}
```

By the first property every minimizer arises from $X$ by an orthogonal transformation $U$ and a
relabelling. So its symmetry group consists of the sixteen transformations $UQU^{-1}$, where $Q$
runs through the symmetry group of $X$, and its convex hull is a polyhedron with the same edges
and faces after the relabelling. By the fourth property the digits of $E_0$ are the first 100
decimal places of the minimal energy.

`thomson_18_points` is the Lean formulation of this theorem. The following declaration is from
[Showcase.lean](Showcase.lean), which contains all definitions that the statement uses and imports
only Mathlib.

```lean
theorem thomson_18_points :
    ∃ a b : ℝ,
      |a - a₀| ≤ 1 / 10 ^ 90 ∧ |b - b₀| ≤ 1 / 10 ^ 90 ∧
      IsUniqueMinimizer (X a b) ∧
      HasSymmetryGroupD4d (X a b) ∧
      IsPolyhedron (X a b) ∧
      E₀ < E (X a b) ∧ E (X a b) < E₀ + 1 / 10 ^ 100
```

The second and the third property are the following definitions of the same file. In the first
four `rotoreflection` and `reflection` are the maps $S$ and $M$, `f^[n]` is the `n`-fold
composition of the map `f` with itself, so that `symmetry k m` is the map $S^kM^m$, and
`IsSymmetry f Z` says that `f` maps the set of the points of `Z` onto itself. In the other two
`edges` and `triangles` are the lists of the 48 pairs and of the 32 triples, and `inner ℝ u p` is
the inner product. Lean numbers the points from 0 to 17 and the coordinates from 0 to 2.

```lean
def rotoreflection (p : Point) : Point :=
  !₂[(p 0 - p 1) / √2, (p 0 + p 1) / √2, -p 2]

def reflection (p : Point) : Point :=
  !₂[p 0, -p 1, p 2]

def symmetry (k : Fin 8) (m : Fin 2) : Point → Point :=
  rotoreflection^[k] ∘ reflection^[m]

def HasSymmetryGroupD4d (Z : Fin 18 → Point) : Prop :=
  (∀ k m, IsSymmetry (symmetry k m) Z) ∧
    ∀ U : Point ≃ₗᵢ[ℝ] Point, IsSymmetry U Z → ∃ k m, ⇑U = symmetry k m

def IsFace (Z : Fin 18 → Point) (S : Set (Fin 18)) : Prop :=
  S.Nonempty ∧ ∃ (u : Point) (c : ℝ), u ≠ 0 ∧
    ∀ i, inner ℝ u (Z i) ≤ c ∧ (inner ℝ u (Z i) = c ↔ i ∈ S)

def IsPolyhedron (Z : Fin 18 → Point) : Prop :=
  ∀ S : Set (Fin 18), IsFace Z S ↔
    (∃ i, S = {i}) ∨ (∃ i j, (i, j) ∈ edges ∧ S = {i, j}) ∨
      (∃ i j k, (i, j, k) ∈ triangles ∧ S = {i, j, k})
```

<table><tr><td>

**Dependencies:** The proof of `thomson_18_points` in
[Showcase_WithProofs.lean](Showcase_WithProofs.lean) compiles and depends only on `propext`,
`Classical.choice` and `Quot.sound`, Lean's three standard axioms. It uses neither
`native_decide` nor `sorry`.

</td></tr></table>

## Lean entry points

- [Showcase.lean](Showcase.lean): the definitions and the statement of the theorem, with `sorry`
  in place of the proof. Mathlib is its only import.
- [Showcase_WithProofs.lean](Showcase_WithProofs.lean): the same definitions and the same
  statement with the complete proof, followed by a test of its axioms.
- [LeanCode/T18/Theorem.lean](LeanCode/T18/Theorem.lean): the theorem in the form of the proof,
  `Thomson18.thomson_eighteen`. It states in addition that the pair of the two heights is unique.
  Its definitions are those of [LeanCode/T18/Basic.lean](LeanCode/T18/Basic.lean).
- [LeanCode/T18/FullReduction.lean](LeanCode/T18/FullReduction.lean): the theorem
  `Thomson18.Pending.localization : Thomson18.Localization`, which says that every stationary
  configuration with at most the energy $120.084467448$ lies near the candidate after a
  relabelling of its points, in the form of a lower bound for the energy minus a quadratic
  penalty. The file takes the statements of the certificates from their modules, among them
  `Thomson18.Deletion.Images.Final.traversal` of
  [LeanCode/T18/DeleteAll.lean](LeanCode/T18/DeleteAll.lean), the traversal of the maps on the
  sphere that arise from the octahedron by splittings of vertices and deletions of edges. From it
  `Thomson18.Cover.maps_via_embedding` concludes that the contact graph of such a configuration
  is, with some numbering of the points, one of the 2,612,771 graphs of a list.
- [LeanCode/T18/LocalResult.lean](LeanCode/T18/LocalResult.lean) and
  [LeanCode/T18/Candidate.lean](LeanCode/T18/Candidate.lean): the local analysis.
  `Thomson18.existsUnique_candidate` is the candidate with its 90 and 100 decimal places,
  `Thomson18.local_thomson_eighteen` the local result with the quadratic gap of the energy near
  the candidate, and `Thomson18.thomson_eighteen_of_localization` the theorem with the
  localization as its only hypothesis.
- [LeanCode/T18/Minimizer.lean](LeanCode/T18/Minimizer.lean) and
  [LeanCode/T18/Stationary.lean](LeanCode/T18/Stationary.lean): the existence of a minimizer and
  the equations of equilibrium at a minimizer (`Thomson18.exists_minimizer`,
  `Thomson18.stationary_of_minimizes`).
- [LeanCode/T18/Geometry.lean](LeanCode/T18/Geometry.lean): the symmetry group. The sixteen maps
  are symmetries for all heights (`Thomson18.Geometry.motion_mem`), and no further orthogonal
  transformation is one (`Thomson18.Geometry.resolve_symmetry`).
- [LeanCode/T18/GeometryHull.lean](LeanCode/T18/GeometryHull.lean) and
  [LeanCode/T18/GeometryBase.lean](LeanCode/T18/GeometryBase.lean): the polyhedron.
  `Thomson18.rings_pair_faces`, `Thomson18.rings_tri_faces` and `Thomson18.rings_large_faces`
  determine the faces of every configuration $X(a,b)$ whose heights agree with $a_0$ and $b_0$ in
  the 90 decimal places, and `Thomson18.Geometry.pair_bounds` proves the bounds for the inner
  products. They rest on facts about a table of rounded coordinates that the kernel decides in
  integers, and on no module of the certificates.
- [comparator.json](comparator.json): Comparator configuration for the theorem and its
  definitions in the two showcase files.

## Repository layout

| Path | Contents |
| --- | --- |
| [Showcase.lean](Showcase.lean) | The statement of the main theorem, self-contained on the basis of Mathlib. |
| [Showcase_WithProofs.lean](Showcase_WithProofs.lean) | The same statement with its proof. |
| [Certificates](Certificates) | The numerical certificates: 22,700 Lean modules with exact data and the kernel checks. The 17,687 modules with large data are stored compressed. The folder [Certificates/Reference](Certificates/Reference) contains a second proof of the theorem, which does not use Lean. |
| [AnalyticArguments](AnalyticArguments) | The proof in the form that Lean verifies (TeX and PDF): the theorem, the statements that Lean takes from the certificates, and the arguments that lead from them to the theorem. |
| [LeanCode](LeanCode) | The Lean code of the verification: statement, checkers, soundness theorems, the contact graph as a map on the sphere and the generation of all such maps, local analysis, symmetry group and polyhedron. |
| [Visualization](Visualization) | The animation above, an SVG file of 85 kB, and the program that writes it. |
| [lakefile.toml](lakefile.toml), [lake-manifest.json](lake-manifest.json), [lean-toolchain](lean-toolchain) | The Lake project. They pin Lean 4.33.0 and the revision of Mathlib. |

## Building

The project uses Lean 4.33.0. The dependencies are pinned in
[lake-manifest.json](lake-manifest.json). To unpack the certificates and to compile the library,
the certificates and both showcase files, run

```sh
python3 Certificates/unpack.py
lake exe cache get
LEAN_NUM_THREADS=4 lake build
```

`Showcase.lean` produces one expected `sorry` warning. `Certificates/unpack.py` unpacks the
compressed modules of the certificates and compares all modules with the SHA-256 values of
[Certificates/MANIFEST.sha256](Certificates/MANIFEST.sha256); it needs Python 3 only.
`LEAN_NUM_THREADS` is the number of modules compiled at a time. The memory decides how many these
can be. Of the modules whose compilation was measured,
`LeanCode/T18/GraphBoundsMarkedSign17L.lean` needs the most, 29 GiB; the modules
`LeanCode/T18/MarkedR14.lean` to `MarkedR18.lean` need 14 GiB, and the measured modules of
[Certificates/T18](Certificates/T18) need at most 10 GiB. A complete build compiles 23,776
modules of this repository on top of Mathlib. The unpacked modules need 5.2 GB of disk space and
the `.lake` directory about 33 GiB.

The proof was compiled in stages on a server that ran other jobs, and a complete build was not
timed in one run. The times of the last stages were recorded: they took 421 hours of CPU time, of
which 390 hours for the modules of `Certificates/T18/DeleteFall` and
`Certificates/T18/DeleteHeavy`, 15 hours for the 111 modules of the last layer of the generation
of the graphs, and 11 hours for 544 blocks of `Certificates/T18/OrderedJobs`. The files were then
arranged in the layout of this repository, without a change to a module or to its name, and Lake
confirmed that the build is up to date for this tree (`lake build --no-build`); only
`Showcase.lean`, `Showcase_WithProofs.lean` and `LeanCode/T18/Theorem.lean` were compiled after
that.

## Verifying the result without Lean

The folder [Certificates/Reference](Certificates/Reference) contains a second computer-assisted
proof of the theorem, with programs in Python and C++ that verify its certificates and do not use
Lean. It is independent of the Lean modules, and the Lean proof does not use it. See
[Certificates/README.md](Certificates/README.md).
