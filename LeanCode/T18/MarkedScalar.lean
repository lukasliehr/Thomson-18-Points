import T18.MarkedCoordinates
import T18.MarkedEstimate

/-! The unchanged slack is a function solely of the three pair products. -/
namespace Thomson18.Marked
open scoped RealInnerProductSpace
open Finset
noncomputable section

open CAP.ThreePoint Labelled

def chord (u : ℝ) := (Real.sqrt (2 - 2*u))⁻¹

def basis (k : Fin 13) (u : ℝ) (z : Ix k) :=
  if z.val < 13-k.val then CAP.Wsos.tV (argument u) z.val else 0

def kernels (r : Fin 19) (k : Fin 13) (u v w : ℝ) :=
  bil r k (basis k u) (basis k v) * Zonal.Q k.val u v w

def root (r : Fin 19) (u v w : ℝ) :=
  (∑ k, kernels r k u v w) +
    (F r u * ((chord v)^3 * (w - u*v)) + F r v * ((chord u)^3 * (w-v*u)))/2

def legVal (r : Fin 19) (u : ℝ) :=
  ∑ l : Fin 12, ell r l * Zonal.P (l.val+1) u

def pairVal (r : Fin 19) (u : ℝ) :=
  (chord u - 2*legVal r u - (root r u u 1 + root r u u 1))/16

def L (r : Fin 19) (u v w : ℝ) :=
  pairVal r u + pairVal r v + pairVal r w -
    2*(root r u v w + root r u w v + root r v w u) -
    (b₀ r + τ r + (18 * legVal r 1)/816)

theorem chord_eq {Y : Configuration} (hy : Admissible Y) (i j : Label) :
    ‖Y i-Y j‖⁻¹ = chord ⟪Y i,Y j⟫ :=
  let he : ‖Y i - Y j‖^2 = 2-2*⟪Y i,Y j⟫ := by
    rw [norm_sub_sq_real,hy.2 i,hy.2 j]
    ring
  by rw [chord, ← he, Real.sqrt_sq (norm_nonneg _)]

theorem bil_scale (r : Fin 19) (k : Fin 13) (u v : Ix k → ℝ) (a b : ℝ) :
    bil r k (fun j => u j * a) (fun j => v j * b) = bil r k u v * (a*b) := by
  simp only [bil, mul_sum, mul_assoc, mul_comm, mul_left_comm]

theorem top_feature (r : Fin 19) (Y : Configuration) (a b : Label) (θ : Angle)
    {i j : Label} (h : i ≠ j) (k : Fin 13) (z : Ix k) :
    feature r Y a b θ i j k z = (basis k ⟪Y i,Y j⟫ z : ℂ) * θ i j ^ k.val := by
  simp only [feature, if_neg h, basis]
  split <;> simp

theorem angular_eq (r : Fin 19) {Y : Configuration} (hy : Admissible Y)
    {a b : Label} (hd : 0 < dt Y a b)
    {i j h : Label} (hij : i ≠ j) (hih : i ≠ h) (k : Fin 13) :
    angular r Y a b (phases Y hy a b) i j h k =
      kernels r k ⟪Y i,Y j⟫ ⟪Y i,Y h⟫ ⟪Y j,Y h⟫ := by
  simp only [angular, top_feature r Y a b _ hij, top_feature r Y a b _ hih,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul, bil_scale, kernels, phase_Q hy hd,
    mul_add]

theorem root_eq (r : Fin 19) {Y : Configuration} (hy : Admissible Y)
    {a b : Label} (hd : 0 < dt Y a b)
    {i j h : Label} (hij : i ≠ j) (hih : i ≠ h) :
    full r Y a b (phases Y hy a b) i j h =
      root r ⟪Y i,Y j⟫ ⟪Y i,Y h⟫ ⟪Y j,Y h⟫ := by
  simp only [full,angular_eq r hy hd hij hih,root,force,directed,if_pos hij,if_pos hih,
    weights,chord_eq hy,tangentProduct,real_inner_comm (Y j) (Y h)]

theorem root_off (r : Fin 19) {Y : Configuration} (hy : Admissible Y)
    {a b : Label} (hd : 0 < dt Y a b)
    {i j h : Label} (hij : i ≠ j) (hih : i ≠ h) :
    collapse (full r Y a b (phases Y hy a b)) i j h =
      root r ⟪Y i,Y j⟫ ⟪Y i,Y h⟫ ⟪Y j,Y h⟫ := by
  simp only [collapse, if_neg hij, if_neg hih, sub_zero, add_zero, root_eq r hy hd hij hih]

theorem root_diag (r : Fin 19) {Y : Configuration} (hy : Admissible Y)
    {a b : Label} (hd : 0 < dt Y a b) {i j : Label} (hij : i ≠ j) :
    diagonal (collapse (full r Y a b (phases Y hy a b))) i j =
      root r ⟪Y i,Y j⟫ ⟪Y i,Y j⟫ 1 + root r ⟪Y i,Y j⟫ ⟪Y i,Y j⟫ 1 :=
  let s := full r Y a b (phases Y hy a b)
  let h₁ : ∀ i j, i ≠ j → collapse s i i j = 0 := fun i j h => by simp [collapse,h]
  let h₂ : ∀ i j, i ≠ j → collapse s i j i = 0 := fun i j h => by simp [collapse,h]
  by
    rw [diagonal, h₁ _ _ hij, h₂ _ _ hij, h₁ _ _ hij.symm, h₂ _ _ hij.symm,
      root_off r hy hd hij hij, root_off r hy hd hij.symm hij.symm]
    simp only [real_inner_self_eq_norm_sq, hy.2, one_pow, real_inner_comm (Y i) (Y j), zero_add, add_zero]

theorem trace_leg (r : Fin 19) {Y : Configuration} (hy : Admissible Y) :
    trace (leg r Y) = 18 * legVal r 1 := by
  simp [trace,leg,legVal,hy.2,Label]

theorem ordinary_eq (r : Fin 19) {Y : Configuration} (hy : Admissible Y)
    {a b : Label} (hd : 0 < dt Y a b) {i j k : Label} (h : Distinct3 i j k) :
    ordinary r Y a b (phases Y hy a b) i j k =
      L r ⟪Y i,Y j⟫ ⟪Y i,Y k⟫ ⟪Y j,Y k⟫ := by
  rw [ordinary,slack,tri,trace_leg r hy,root_off r hy hd h.1 h.2.1,
    root_off r hy hd h.1.symm h.2.2,root_off r hy hd h.2.1.symm h.2.2.symm]
  simp only [share,root_diag r hy hd h.1,root_diag r hy hd h.2.1,root_diag r hy hd h.2.2,
    real_inner_comm (Y i) (Y j),real_inner_comm (Y j) (Y k),real_inner_comm (Y i) (Y k),
    chord_eq hy,L,pairVal,legVal,leg]
end
end Thomson18.Marked

