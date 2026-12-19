import T18.MarkedClear

/-! Two remaining sign tests expressed with the same variables as the
external polynomial verifiers. The cleared expressions have no variable
reciprocals. -/
namespace Thomson18.Marked
open scoped RealInnerProductSpace
open Finset
noncomputable section

namespace Poly

def OrdinaryChecks : Prop :=
  ∀ r x y z, |x| ≤ 1 → |y| ≤ 1 → |z| ≤ 1 → x ≤ y → y ≤ z →
    Plain.prod x ≤ 744/1000 → 0 ≤ det (Plain.prod x) (Plain.prod y) (Plain.prod z) →
      0 ≤ 2^52 * ordinary r (Plain.radius x) (Plain.radius y) (Plain.radius z)

def left (i j : Fin 19) (x y z e : ℝ) :=
  blend i j (dot x) (P i x y z e) (P j x y z e)

def right (i j : Fin 19) (x y z σ : ℝ) :=
  σ * blend i j (dot x) (Q i x y z) (Q j x y z)

def MarkedChecks : Prop :=
  ∀ m i j, Adjacent m i j → ∀ x y z σ e : ℝ, 0 < x → 0 < y → 0 < z →
    t₀ i ≤ dot x → dot x ≤ t₀ j → Interval (dot y) → Interval (dot z) →
    0 ≤ det (dot y) (dot z) (dot x) → Cases m (dot y) (dot z) σ e →
    0 ≤ left i j x y z e + right i j x y z σ * Real.sqrt (det (dot y) (dot z) (dot x))

theorem ordered_checks (h : OrdinaryChecks) : SortedTest :=
  Plain.sorted_of_power (fun r x y z hx hy hz hxy hyz hx' hd =>
    (h r x y z hx hy hz hxy hyz hx' hd).trans_eq (power_eq r hx hy hz).symm)

theorem clearing (i j : Fin 19) {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (σ e : ℝ) :
    left i j x y z e + right i j x y z σ * Real.sqrt (det (dot y) (dot z) (dot x)) =
    denom x y z * (Pmix i j (dot x) (dot y) (dot z) e +
      Qmix i j (dot x) (dot y) (dot z) σ * Real.sqrt (det (dot y) (dot z) (dot x))) := by
  simp only [left, right, P_eq _ hx hy hz, Q_eq _ hy hz, Pmix, Qmix, blend]
  ring

def distance (t : ℝ) := Real.sqrt (2-2*t)

theorem dot_distance {t : ℝ} (ht : t < 1) : dot (distance t) = t := by
  rw [dot, distance, Real.sq_sqrt (show 0 ≤ 2-2*t by linarith)]
  ring

theorem dist_pos {t : ℝ} (ht : t < 1) : 0 < distance t :=
  Real.sqrt_pos.mpr (by linarith)

theorem marked_checks (h : MarkedChecks) : BandTest :=
  bands_of_split fun m i j hij t u v σ e hl hr hu hv hd hc =>
    let ht := hr.trans_lt (knot_bounds j).2
    let hu' : u < 1 := by linarith only [hu.2]
    let hv' : v < 1 := by linarith only [hv.2]
    let x := distance t
    let y := distance u
    let z := distance v
    let hx := dist_pos ht
    let hy := dist_pos hu'
    let hz := dist_pos hv'
    let ex : dot x = t := dot_distance ht
    let ey : dot y = u := dot_distance hu'
    let ez : dot z = v := dot_distance hv'
    let he := h m i j hij x y z σ e hx hy hz (hl.trans_eq ex.symm) (ex.trans_le hr)
      (ey.symm ▸ hu) (ez.symm ▸ hv) (by simpa only [ex,ey,ez] using hd)
      (by simpa only [ey,ez] using hc)
    let h₀ : 0 < denom x y z := pow_pos (mul_pos (mul_pos hx hy) hz) _
    let h₁ := nonneg_of_mul_nonneg_right (he.trans_eq (clearing i j hx hy hz σ e)) h₀
    by simpa only [dot_distance ht,dot_distance hu',dot_distance hv'] using h₁

open Leaf in
/-- On each passing marked leaf the integer coefficient comparisons apply
to the cleared P and Q directly, including the sign in Q. -/
theorem on_leaf {ι : Type} [Fintype ι] {i j : Fin 19} {x y z σ e : ℝ}
    (w : ι → ℝ) (hw : ∑ k, w k = 1) (h0 : ∀ k, 0 ≤ w k)
    (p q l h : ι → ℤ) (a b c : ℤ) (ha : 0 ≤ a) (hb : 0 < b) {s : ℝ} (hs : 0 < s)
    (haz : (a:ℝ) ≤ (grid:ℝ)*Real.sqrt (det (dot y) (dot z) (dot x)))
    (hzb : (grid:ℝ)*Real.sqrt (det (dot y) (dot z) (dot x)) ≤ b)
    (hl : avg w (fun k => (l k:ℝ)*grid) ≤ ((grid:ℝ)*Real.sqrt (det (dot y) (dot z) (dot x)))^2)
    (hu : ((grid:ℝ)*Real.sqrt (det (dot y) (dot z) (dot x)))^2 ≤ avg w (fun k => (h k:ℝ)*grid))
    (hp : avg w (fun k => (p k:ℝ)*grid) ≤ left i j x y z e * s * grid)
    (hq : avg w (fun k => (q k:ℝ)) ≤ right i j x y z σ * s)
    (test : ∀ k, row (p k) (q k) (l k) (h k) a b c) :
    0 ≤ left i j x y z e + right i j x y z σ * Real.sqrt (det (dot y) (dot z) (dot x)) :=
  integer_leaf w hw h0 p q l h a b c ha hb hs haz hzb hl hu hp hq test

theorem sign_tests (h : OrdinaryChecks) (k : MarkedChecks) : SignTests :=
  signTests_of_domains (ordered_checks h) (marked_checks k)

end Poly
end
end Thomson18.Marked

