import T18.GapMeridian

/-! Equivariance and a simultaneous first variation on both orbits. -/
noncomputable section
namespace Thomson18.Gap
open scoped RealInnerProductSpace
open Finset

open Filter

theorem rowForce_equivariant {Q : Point ≃ₗᵢ[ℝ] Point} {σ : Equiv.Perm Label}
    {X : Configuration} (h : ∀ i, Q (X i) = X (σ i)) (i : Label) :
    Q (rowForce X i) = rowForce X (σ i) :=
  let he : ∀ x y, Q (forceTerm x y) = forceTerm (Q x) (Q y) := fun x y => by
    rw [forceTerm, forceTerm, map_smul, map_sub, map_smul, Q.inner_map_map,
      ← map_sub Q x y, Q.norm_map]
  calc
    _ = ∑ j, Q (forceTerm (X i) (X j)) := map_sum Q _ _
    _ = ∑ j, forceTerm (X (σ i)) (X (σ j)) :=
      sum_congr rfl fun j _ => by rw [he, h, h]
    _ = _ := Equiv.sum_comp σ (fun j => forceTerm (X (σ i)) (X j))

def direction (p : ℝ × ℝ) := rowForce (rings p.1 p.2)

def path (p : ℝ × ℝ) (t : ℝ) : Configuration :=
  let q := line p (direction p 2 2) (direction p 10 2) t
  rings q.1 q.2

theorem path_zero (p : ℝ × ℝ) : path p 0 = rings p.1 p.2 := by
  simp only [path, line_zero]

def Velocity (p : ℝ × ℝ) (i : Label) : Prop :=
  HasDerivAt (fun t => path p t i) (direction p i) 0

theorem velocity_map {Q : Point ≃ₗᵢ[ℝ] Point} {σ : Equiv.Perm Label}
    (h : ∀ a b i, Q (rings a b i) = rings a b (σ i)) (p : ℝ × ℝ) (i : Label)
    (hd : Velocity p i) : Velocity p (σ i) :=
  let e : Q (direction p i) = direction p (σ i) := rowForce_equivariant (h p.1 p.2) i
  let he : ∀ t, Q (path p t i) = path p t (σ i) := fun _ => h _ _ _
  let hf : HasDerivAt (fun t => Q (path p t i)) (Q (direction p i)) 0 :=
    deriv_map (g := fun t => path p t i) hd Q.toContinuousLinearEquiv.toContinuousLinearMap
  (hf.congr_deriv e).congr_of_eventuallyEq (Eventually.of_forall (fun t => (he t).symm))

theorem velocity_pole {p : ℝ × ℝ} (h : direction p 0 = 0) : Velocity p 0 :=
  (hasDerivAt_const (0:ℝ) (!₂[0,0,1] : Point)).congr_deriv h.symm

private theorem deriv_affine (x u : ℝ) :
    HasDerivAt (fun t : ℝ => x + t*u) u 0 :=
  (((hasDerivAt_id' (0:ℝ)).mul_const u).const_add x).congr_deriv (one_mul _)

theorem velocity_A {p : ℝ × ℝ} (hp : Height.K p)
    (ha : Admissible (rings p.1 p.2)) (hy : direction p 2 1 = 0) :
    Velocity p 2 :=
  let v := direction p 2
  let g := fun t : ℝ => p.1 + t * v 2
  let h₀ : g 0 = p.1 := by simp [g]
  let hi := (interior_K hp).1
  let hr : 0 < 1-(g 0)^2 := by nlinarith [h₀,hi.1,hi.2]
  let ht : ⟪meridian p.1,v⟫ = 0 := rowForce_tangent ha 2
  deriv_meridian (g := g) (v := v) (deriv_affine p.1 (v 2)) hr hy (by rw [h₀, ht])

theorem velocity_B {p : ℝ × ℝ} (hp : Height.K p)
    (ha : Admissible (rings p.1 p.2)) (hy : direction p 10 1 = 0) :
    Velocity p 10 :=
  let v := direction p 10
  let g := fun t : ℝ => -p.2 + t * v 2
  let h₀ : g 0 = -p.2 := by simp [g]
  let hi := (interior_K hp).2
  let hr : 0 < 1-(g 0)^2 := by nlinarith [h₀,hi.1,hi.2]
  let hp' : meridian (-p.2) = rings p.1 p.2 10 :=
    show (!₂[Real.sqrt (1-(-p.2)^2), 0, -p.2] : Point) =
         (!₂[Real.sqrt (1-p.2^2), 0, -p.2] : Point) from by rw [neg_sq]
  let ht : ⟪meridian (g 0),v⟫ = 0 := by rw [h₀, hp', show ⟪rings p.1 p.2 10,v⟫ = 0 from rowForce_tangent ha 10]
  let he : ∀ t, path p t 10 = meridian (g t) := fun t =>
    show (!₂[Real.sqrt (1-(-(g t))^2), 0, -(-(g t))] : Point) =
      (!₂[Real.sqrt (1-(g t)^2), 0, g t] : Point) from by rw [neg_sq, neg_neg]
  (deriv_meridian (g := g) (v := v) (deriv_affine (-p.2) (v 2)) hr hy ht).congr_of_eventuallyEq
    (Eventually.of_forall he)

theorem stationary_of_velocities {p : ℝ × ℝ} (hp : Height.K p)
    (ha : Admissible (rings p.1 p.2))
    (hm : ∀ q, Height.J q → p ≠ q → Height.f p < Height.f q)
    (hd : ∀ i, Velocity p i) : Stationary (rings p.1 p.2) :=
  let hl : IsLocalMin (fun t => energy (path p t)) 0 :=
    line_min hp hm (direction p 2 2) (direction p 10 2)
  let ht : ∀ i, ⟪path p 0 i, direction p i⟫ = 0 := fun i => by
    simpa only [path_zero, direction] using rowForce_tangent ha i
  let he := hasDerivAt_energy (Z := path p) (s := 0) (D := direction p)
    ((path_zero p).symm ▸ ha) hd ht
  let hz : ∑ i, ⟪direction p i, direction p i⟫ = 0 := by
    simpa only [path_zero, direction] using hl.hasDerivAt_eq_zero he
  fun i => inner_self_eq_zero.mp
    ((sum_eq_zero_iff_of_nonneg (fun i _ => real_inner_self_nonneg)).mp hz i (mem_univ i))

end Thomson18.Gap

