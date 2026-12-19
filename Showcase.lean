import Mathlib

/-!
# The Thomson problem for 18 points

The Thomson problem asks for the configurations of `N` points on the unit sphere of `ℝ³` that
minimize the Coulomb energy, the sum of the reciprocal distances over all pairs of points.
This file states its solution for `N = 18`: the minimizer consists of the two poles and of four
squares in parallel planes, each of them rotated by `π/4` against the next, it is unique up to
orthogonal transformations and relabelling of the points, its symmetry group is the group `D₄d`
of order 16, and its convex hull is a polyhedron with 48 edges and 32 triangular faces.

All definitions needed to read the statement are included here, and Mathlib is the only import.
The same statement, with its proof, appears in `Showcase_WithProofs.lean`.
-/

noncomputable section

namespace Thomson18Points

/-! ## Configurations and Coulomb energy -/

/-- Three-dimensional Euclidean space. -/
abbrev Point := EuclideanSpace ℝ (Fin 3)

/-- Eighteen distinct points on the unit sphere. -/
def IsConfiguration (Y : Fin 18 → Point) : Prop :=
  (∀ i, ‖Y i‖ = 1) ∧ Function.Injective Y

/-- The Coulomb energy, summed over the 153 unordered pairs of points.
(For two equal points Lean evaluates `1 / 0` to `0`; the theorem below concerns configurations
of distinct points only.) -/
def E (Y : Fin 18 → Point) : ℝ :=
  ∑ i : Fin 18, ∑ j : Fin 18 with i < j, 1 / ‖Y i - Y j‖

/-- `Y` arises from `Z` by an orthogonal transformation and a permutation of the labels.
Here `Point ≃ₗᵢ[ℝ] Point` is the type of the linear isometries of `ℝ³` onto itself, that is, of
the orthogonal transformations, and `Equiv.Perm (Fin 18)` is the type of the permutations of the
labels `0, …, 17`. -/
def Congruent (Y Z : Fin 18 → Point) : Prop :=
  ∃ (U : Point ≃ₗᵢ[ℝ] Point) (σ : Equiv.Perm (Fin 18)),
    ∀ i, Y i = U (Z (σ i))

/-- `Z` is a configuration that attains the global minimum of the energy, and equality occurs
exactly at its congruent copies. -/
def IsUniqueMinimizer (Z : Fin 18 → Point) : Prop :=
  IsConfiguration Z ∧ ∀ Y, IsConfiguration Y →
    E Z ≤ E Y ∧ (E Y = E Z ↔ Congruent Y Z)

/-! ## Two poles and four squares -/

/-- `X(a, b)` consists of the two poles `(0, 0, ±1)` and of four squares in the planes at the
heights `a`, `b`, `-b` and `-a`. The squares at the heights `a` and `-b` have their corners in the
directions `(±1, 0)` and `(0, ±1)` of the plane, and the squares at the heights `b` and `-a` are
rotated by `π/4` against them: their corners lie in the directions `(±1, ±1)`. A corner at the
height `h` has the distance `√(1 - h²)` from the axis through the poles, so that all points lie on
the unit sphere if `|a| ≤ 1` and `|b| ≤ 1`. Here `!₂[x, y, z]` is the Euclidean vector with
coordinates `(x, y, z)`, and `![x₀, …, x₁₇]` is the family with the entries `x₀, …, x₁₇`. -/
def X (a b : ℝ) : Fin 18 → Point :=
  let r : ℝ := √(1 - a ^ 2)
  let s : ℝ := √((1 - b ^ 2) / 2)
  let t : ℝ := √(1 - b ^ 2)
  let q : ℝ := √((1 - a ^ 2) / 2)
  ![!₂[ 0,  0,  1], !₂[ 0,  0, -1],
    !₂[ r,  0,  a], !₂[ 0,  r,  a], !₂[-r,  0,  a], !₂[ 0, -r,  a],
    !₂[ s,  s,  b], !₂[-s,  s,  b], !₂[-s, -s,  b], !₂[ s, -s,  b],
    !₂[ t,  0, -b], !₂[ 0,  t, -b], !₂[-t,  0, -b], !₂[ 0, -t, -b],
    !₂[ q,  q, -a], !₂[-q,  q, -a], !₂[-q, -q, -a], !₂[ q, -q, -a]]

/-! ## The symmetry group -/

/-- The rotoreflection `S`: the rotation by `π/4` about the axis through the poles, followed by
the reflection in the plane of the equator. It maps `(p₀, p₁, p₂)` to
`((p₀ - p₁)/√2, (p₀ + p₁)/√2, -p₂)`. -/
def rotoreflection (p : Point) : Point :=
  !₂[(p 0 - p 1) / √2, (p 0 + p 1) / √2, -p 2]

/-- The reflection `M` in the plane through the poles and the point `(1, 0, 0)`. It maps
`(p₀, p₁, p₂)` to `(p₀, -p₁, p₂)`. -/
def reflection (p : Point) : Point :=
  !₂[p 0, -p 1, p 2]

/-- The sixteen orthogonal transformations `S^k ∘ M^m`, for `k = 0, …, 7` and `m = 0, 1`, which
form the group `D₄d`. Here `f^[n]` is the `n`-fold composition of the map `f` with itself. For
`k = 0` and `m = 0` the map is the identity. The other maps with `m = 0` are the rotations by
`π/2`, `π` and `3π/2` about the axis through the poles (`k = 2, 4, 6`) and four rotoreflections
(`k` odd). The maps with `m = 1` are the reflections in the four planes through the axis that
contain corners of the squares (`k` even) and the rotations by `π` about four axes in the plane of
the equator (`k` odd). -/
def symmetry (k : Fin 8) (m : Fin 2) : Point → Point :=
  rotoreflection^[k] ∘ reflection^[m]

/-- The map `f` of `ℝ³` is a symmetry of the configuration `Z`: it maps the set of the points of
`Z` onto itself. Here `Set.range Z` is the set `{Z 0, …, Z 17}` of the points of `Z`, and
`f '' S` is the image of the set `S` under `f`. -/
def IsSymmetry (f : Point → Point) (Z : Fin 18 → Point) : Prop :=
  f '' Set.range Z = Set.range Z

/-- The symmetry group of `Z` is the group `D₄d` of order 16: the sixteen maps `symmetry k m` are
symmetries of `Z`, and every orthogonal transformation that is a symmetry of `Z` is one of them.
Here `⇑U` is the orthogonal transformation `U` as a map of `ℝ³`. -/
def HasSymmetryGroupD4d (Z : Fin 18 → Point) : Prop :=
  (∀ k m, IsSymmetry (symmetry k m) Z) ∧
    ∀ U : Point ≃ₗᵢ[ℝ] Point, IsSymmetry U Z → ∃ k m, ⇑U = symmetry k m

/-! ## The polyhedron -/

/-- The 48 edges of the polyhedron, as pairs of labels. -/
def edges : List (Fin 18 × Fin 18) :=
  [(0, 2), (0, 3), (0, 4), (0, 5), (1, 14), (1, 15), (1, 16), (1, 17), (2, 3), (2, 5), (2, 6),
   (2, 9), (2, 10), (3, 4), (3, 6), (3, 7), (3, 11), (4, 5), (4, 7), (4, 8), (4, 12), (5, 8),
   (5, 9), (5, 13), (6, 10), (6, 11), (6, 14), (7, 11), (7, 12), (7, 15), (8, 12), (8, 13), (8, 16),
   (9, 10), (9, 13), (9, 17), (10, 14), (10, 17), (11, 14), (11, 15), (12, 15), (12, 16), (13, 16),
   (13, 17), (14, 15), (14, 17), (15, 16), (16, 17)]

/-- The 32 triangular faces of the polyhedron, as triples of labels. -/
def triangles : List (Fin 18 × Fin 18 × Fin 18) :=
  [(0, 2, 3), (0, 2, 5), (0, 3, 4), (0, 4, 5), (1, 14, 15), (1, 14, 17), (1, 15, 16), (1, 16, 17),
   (2, 3, 6), (2, 5, 9), (2, 6, 10), (2, 9, 10), (3, 4, 7), (3, 6, 11), (3, 7, 11), (4, 5, 8),
   (4, 7, 12), (4, 8, 12), (5, 8, 13), (5, 9, 13), (6, 10, 14), (6, 11, 14), (7, 11, 15),
   (7, 12, 15), (8, 12, 16), (8, 13, 16), (9, 10, 17), (9, 13, 17), (10, 14, 17), (11, 14, 15),
   (12, 15, 16), (13, 16, 17)]

/-- The points of `Z` with a label in `S` form a face of the convex hull of `Z`: there is a plane
`⟨u, p⟩ = c` with all points of `Z` on one side, `⟨u, Z i⟩ ≤ c`, that contains the points with a
label in `S` and no other point of `Z`, and `S` is not empty. Here `inner ℝ u p` is the inner
product `⟨u, p⟩` of `ℝ³`. -/
def IsFace (Z : Fin 18 → Point) (S : Set (Fin 18)) : Prop :=
  S.Nonempty ∧ ∃ (u : Point) (c : ℝ), u ≠ 0 ∧
    ∀ i, inner ℝ u (Z i) ≤ c ∧ (inner ℝ u (Z i) = c ↔ i ∈ S)

/-- The convex hull of `Z` is a polyhedron with the 18 vertices `Z 0, …, Z 17`, the 48 edges of the
list `edges` and the 32 triangular faces of the list `triangles`: the faces of `Z` are its single
points, the pairs of `edges` and the triples of `triangles`, and no other sets. -/
def IsPolyhedron (Z : Fin 18 → Point) : Prop :=
  ∀ S : Set (Fin 18), IsFace Z S ↔
    (∃ i, S = {i}) ∨ (∃ i j, (i, j) ∈ edges ∧ S = {i, j}) ∨
      (∃ i j k, (i, j, k) ∈ triangles ∧ S = {i, j, k})

/-! ## The main theorem -/

/-- A decimal number with 90 decimal places, which approximates the height `a` of the theorem. -/
def a₀ : ℝ :=
  0.675147168450299624849663852419670019158890846107568140591326686466757355836231154481285087

/-- A decimal number with 90 decimal places, which approximates the height `b` of the theorem. -/
def b₀ : ℝ :=
  0.203410424343164995954981158919754598129978946013988007288443337501338158472157597407654700

/-- A decimal number with 100 decimal places, which approximates the minimal energy from below. -/
def E₀ : ℝ :=
  120.0844674474923186430879863802260987762809341873729040434494099583336579326092259505532346126945306232

/-- **The Thomson problem for 18 points.** There are real numbers `a` and `b` with the following
properties.

* `a` and `b` agree with the decimal numbers `a₀` and `b₀` up to `10⁻⁹⁰`.
* `X(a, b)` is a configuration of 18 distinct points on the unit sphere, every such configuration
  `Y` satisfies `E(X(a, b)) ≤ E(Y)`, and equality holds exactly when `Y` arises from `X(a, b)` by
  an orthogonal transformation and a relabelling of the points.
* The symmetry group of `X(a, b)` is the group `D₄d` of order 16: the sixteen maps `symmetry k m`
  map the set of the points of `X(a, b)` onto itself, and they are the only orthogonal
  transformations with this property.
* The convex hull of `X(a, b)` is a polyhedron with 18 vertices, 48 edges and 32 triangular
  faces: a plane that has all points of `X(a, b)` on one side and contains one of them contains
  exactly one of them, or the two points of one of the 48 edges, or the three points of one of the
  32 triangles, and each of these sets occurs.
* The minimal energy `E(X(a, b))` lies strictly between `E₀` and `E₀ + 10⁻¹⁰⁰`, so that the
  digits of `E₀` are its first 100 decimal places.

Every minimizer arises from `X(a, b)` by an orthogonal transformation and a relabelling of the
points, so that its symmetry group and its convex hull arise from those of `X(a, b)` by the same
orthogonal transformation. -/
theorem thomson_18_points :
    ∃ a b : ℝ,
      |a - a₀| ≤ 1 / 10 ^ 90 ∧ |b - b₀| ≤ 1 / 10 ^ 90 ∧
      IsUniqueMinimizer (X a b) ∧
      HasSymmetryGroupD4d (X a b) ∧
      IsPolyhedron (X a b) ∧
      E₀ < E (X a b) ∧ E (X a b) < E₀ + 1 / 10 ^ 100 := by
  sorry

end Thomson18Points
