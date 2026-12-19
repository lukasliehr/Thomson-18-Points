import Mathlib
import T18.Theorem

/-!
# The Thomson problem for 18 points

The Thomson problem asks for the configurations of `N` points on the unit sphere of `ℝ³` that
minimize the Coulomb energy, the sum of the reciprocal distances over all pairs of points.
This file states its solution for `N = 18`: the minimizer consists of the two poles and of four
squares in parallel planes, each of them rotated by `π/4` against the next, it is unique up to
orthogonal transformations and relabelling of the points, its symmetry group is the group `D₄d`
of order 16, and its convex hull is a polyhedron with 48 edges and 32 triangular faces.

All definitions needed to read the statement are included here.
This companion supplies the complete proof of the statement in `Showcase.lean`.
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

/-! ## Translation to the definitions of the proof

The proof in `LeanCode` and `Certificates` states the theorem for the family `Thomson18.rings`, with
the heights and the energy enclosed between consecutive integers after multiplication by a power
of ten (`Thomson18.StrictDigits`), with the set of the symmetries (`Thomson18.Symmetries`) and with
the sets of the labels in a supporting plane (`Thomson18.supportSets`). The lemmas of this section
translate its statements to the definitions above. -/

/-- The family `X(a, b)` is the family of the proof. -/
private theorem X_eq (a b : ℝ) : X a b = Thomson18.rings a b := rfl

private theorem isConfiguration_iff (Y : Fin 18 → Point) :
    IsConfiguration Y ↔ Thomson18.Admissible Y := and_comm

private theorem E_eq (Y : Fin 18 → Point) : E Y = Thomson18.energy Y := by
  simp only [E, Thomson18.energy, Finset.sum_filter, one_div]

private theorem congruent_iff (Y Z : Fin 18 → Point) :
    Congruent Y Z ↔ Thomson18.Congruent Z Y :=
  ⟨fun ⟨U, σ, h⟩ => ⟨σ, U, h⟩, fun ⟨σ, U, h⟩ => ⟨U, σ, h⟩⟩

/-- A number whose product with `10ⁿ` lies strictly between `k` and `k + 1`. -/
private theorem bounds_of_digits {x : ℝ} {k n : ℕ} (h : Thomson18.StrictDigits x k n) :
    (k : ℝ) / 10 ^ n < x ∧ x < (k : ℝ) / 10 ^ n + 1 / 10 ^ n := by
  have hp : (0 : ℝ) < 10 ^ n := by positivity
  refine ⟨(div_lt_iff₀ hp).mpr h.1, ?_⟩
  rw [← add_div, lt_div_iff₀ hp]
  exact h.2

private theorem a₀_eq : a₀ =
    ((675147168450299624849663852419670019158890846107568140591326686466757355836231154481285087 : ℕ) : ℝ) /
      10 ^ 90 := by
  norm_num [a₀]

private theorem b₀_eq : b₀ =
    ((203410424343164995954981158919754598129978946013988007288443337501338158472157597407654700 : ℕ) : ℝ) /
      10 ^ 90 := by
  norm_num [b₀]

private theorem E₀_eq : E₀ =
    ((1200844674474923186430879863802260987762809341873729040434494099583336579326092259505532346126945306232 : ℕ) : ℝ) /
      10 ^ 100 := by
  norm_num [E₀]

/-- The powers of the rotoreflection are those of the proof. -/
private theorem spinPow_eq (n : ℕ) : ⇑(Thomson18.Geometry.spinPow n) = rotoreflection^[n] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ', ← ih]
    rfl

/-- The sixteen maps are the sixteen orthogonal transformations of the proof. -/
private theorem symmetry_eq (k : Fin 8) (e : Bool) :
    symmetry k (if e then 1 else 0) = ⇑(Thomson18.Geometry.motion (k, e)) := by
  cases e
  · simp [symmetry, Thomson18.Geometry.motion, spinPow_eq]
  · funext p
    simp [symmetry, Thomson18.Geometry.motion, spinPow_eq]
    rfl

/-- The symmetry group, from the theorems `Thomson18.Geometry.motion_mem` and
`Thomson18.Geometry.resolve_symmetry` of the proof. -/
private theorem symmetryGroup {a b : ℝ}
    (ha : Thomson18.StrictDigits a
      675147168450299624849663852419670019158890846107568140591326686466757355836231154481285087 90)
    (hb : Thomson18.StrictDigits b
      203410424343164995954981158919754598129978946013988007288443337501338158472157597407654700 90) :
    HasSymmetryGroupD4d (X a b) := by
  refine ⟨fun k m => ?_, fun U hU => ?_⟩
  · have h : ∀ e : Bool, IsSymmetry (symmetry k (if e then 1 else 0)) (X a b) := fun e => by
      rw [symmetry_eq]
      exact Thomson18.Geometry.motion_mem a b (k, e)
    fin_cases m
    · exact h false
    · exact h true
  · obtain ⟨⟨k, e⟩, rfl⟩ := Thomson18.Geometry.resolve_symmetry ha hb hU
    exact ⟨k, if e then 1 else 0, (symmetry_eq k e).symm⟩

/-- A face with finitely many labels, in the terms of the proof. -/
private theorem isFace_coe (Z : Fin 18 → Point) (s : Finset (Fin 18)) :
    IsFace Z (s : Set (Fin 18)) ↔ s.Nonempty ∧ s ∈ Thomson18.supportSets Z s.card := by
  constructor
  · rintro ⟨hne, u, c, hu, h⟩
    exact ⟨Finset.coe_nonempty.mp hne, rfl, u, c, hu,
      fun i => ⟨(h i).1, Finset.mem_coe.symm.trans (h i).2.symm⟩⟩
  · rintro ⟨hne, -, u, c, hu, h⟩
    exact ⟨Finset.coe_nonempty.mpr hne, u, c, hu,
      fun i => ⟨(h i).1, (h i).2.symm.trans Finset.mem_coe.symm⟩⟩

/-- The list of the edges is the list of the proof. -/
private theorem edges_eq : edges = Thomson18.Geometry.pairs := rfl

set_option maxRecDepth 40000 in
/-- The triangles of the proof are those of the list `triangles`, in another order of their
corners. -/
private theorem triangles_cover : ∀ t ∈ Thomson18.Geometry.triples, ∃ u ∈ triangles,
    Thomson18.Geometry.triFin t = Thomson18.Geometry.triFin u := by
  decide +kernel

set_option maxRecDepth 40000 in
private theorem triangles_faces : ∀ u ∈ triangles, ∃ t ∈ Thomson18.Geometry.triples,
    Thomson18.Geometry.triFin t = Thomson18.Geometry.triFin u := by
  decide +kernel

/-- The polyhedron, from the theorems `Thomson18.rings_pair_faces`, `Thomson18.rings_tri_faces`
and `Thomson18.rings_large_faces` of the proof. -/
private theorem polyhedron {a b : ℝ}
    (ha : Thomson18.StrictDigits a
      675147168450299624849663852419670019158890846107568140591326686466757355836231154481285087 90)
    (hb : Thomson18.StrictDigits b
      203410424343164995954981158919754598129978946013988007288443337501338158472157597407654700 90) :
    IsPolyhedron (X a b) := by
  intro S
  obtain ⟨s, rfl⟩ : ∃ s : Finset (Fin 18), (s : Set (Fin 18)) = S :=
    ⟨S.toFinite.toFinset, S.toFinite.coe_toFinset⟩
  rw [isFace_coe, X_eq]
  constructor
  · rintro ⟨hne, hs⟩
    rcases Nat.lt_or_ge s.card 4 with h4 | h4
    · have h0 : s.card ≠ 0 := fun h => hne.ne_empty (Finset.card_eq_zero.mp h)
      have hc : s.card = 1 ∨ s.card = 2 ∨ s.card = 3 := by omega
      rcases hc with hc | hc | hc
      · -- a single point
        obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hc
        exact Or.inl ⟨i, Finset.coe_singleton i⟩
      · -- two points in a supporting plane form an edge of the list
        rw [hc, Thomson18.rings_pair_faces ha hb] at hs
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs)
        exact Or.inr (Or.inl ⟨p.1, p.2, hp, Finset.coe_pair⟩)
      · -- three points in a supporting plane form a triangle of the list
        rw [hc, Thomson18.rings_tri_faces ha hb] at hs
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs)
        obtain ⟨u, hu, e⟩ := triangles_cover t ht
        refine Or.inr (Or.inr ⟨u.1, u.2.1, u.2.2, hu, ?_⟩)
        rw [e]
        simp [Thomson18.Geometry.triFin]
    · -- no supporting plane contains four points
      rw [Thomson18.rings_large_faces ha hb _ h4] at hs
      exact absurd hs (Set.notMem_empty _)
  · rintro (⟨i, hi⟩ | ⟨i, j, hij, hS⟩ | ⟨i, j, k, hijk, hS⟩)
    · -- every point is a vertex: the plane `⟨X i, p⟩ = 1` touches the sphere at `X i`
      obtain rfl : s = {i} := Finset.coe_eq_singleton.mp hi
      refine ⟨Finset.singleton_nonempty i, Thomson18.Geometry.expose rfl
        (Finset.singleton_nonempty i) (Thomson18.rings a b i) 1 one_pos (fun k hk => ?_)
        (fun k hk => ?_)⟩
      · rw [Finset.mem_singleton.mp hk, real_inner_self_eq_norm_sq,
          Thomson18.Geometry.unit ha hb, one_pow]
      · have hne : i ≠ k := fun h => hk (Finset.mem_singleton.mpr h.symm)
        exact (Thomson18.Geometry.right_bound (Thomson18.Geometry.cells ha hb) i k hne).trans
          (by norm_num)
    · -- the edges of the list
      obtain rfl : s = {i, j} := Finset.coe_eq_pair.mp hS
      have h : ({i, j} : Finset (Fin 18)) ∈ Thomson18.supportSets (Thomson18.rings a b) 2 := by
        rw [Thomson18.rings_pair_faces ha hb]
        exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨(i, j), hij, rfl⟩)
      exact ⟨Finset.insert_nonempty _ _, by rw [h.1]; exact h⟩
    · -- the triangles of the list
      obtain rfl : s = {i, j, k} := Finset.coe_injective (by rw [hS]; simp)
      have h : ({i, j, k} : Finset (Fin 18)) ∈ Thomson18.supportSets (Thomson18.rings a b) 3 := by
        rw [Thomson18.rings_tri_faces ha hb]
        obtain ⟨t, ht, e⟩ := triangles_faces (i, j, k) hijk
        exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨t, ht, e⟩)
      exact ⟨Finset.insert_nonempty _ _, by rw [h.1]; exact h⟩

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
  -- The theorem in the form of the proof (`LeanCode/T18/Theorem.lean`), for the family
  -- `Thomson18.rings`.
  obtain ⟨p, ⟨ha, hb, hadm, hopt, hE, -⟩, -⟩ := Thomson18.thomson_eighteen
  have hA := bounds_of_digits ha
  have hB := bounds_of_digits hb
  have hEn := bounds_of_digits hE
  have hpos : (0 : ℝ) < 1 / 10 ^ 90 := by positivity
  refine ⟨p.1, p.2, ?_, ?_, ⟨(isConfiguration_iff _).mpr hadm, fun Y hY => ?_⟩,
    symmetryGroup ha hb, polyhedron ha hb, ?_, ?_⟩
  · -- the height `a`
    rw [a₀_eq, abs_le]
    constructor <;> linarith [hA.1, hA.2]
  · -- the height `b`
    rw [b₀_eq, abs_le]
    constructor <;> linarith [hB.1, hB.2]
  · -- minimality and the case of equality
    rw [E_eq, E_eq, congruent_iff]
    exact hopt Y ((isConfiguration_iff Y).mp hY)
  · -- the lower bound of the minimal energy
    rw [E₀_eq, E_eq]
    exact hEn.1
  · -- the upper bound of the minimal energy
    rw [E₀_eq, E_eq]
    exact hEn.2

end Thomson18Points

/--
info: 'Thomson18Points.thomson_18_points' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Thomson18Points.thomson_18_points
