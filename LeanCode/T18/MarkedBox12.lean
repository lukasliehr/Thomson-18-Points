import T18.MarkedC03
import CAP.Wsos.Cheb

/-! # A product-coordinate alternative for the ordinary C03 slack

Use two univariate tables on each axis. A is a lower approximation of
the radial part, and D approximates the cubed reciprocal chord with
two-sided error ε. The remaining dependence on the other coordinates
only costs 2Bε per axis, with B the sum of absolute force coefficients.
The three mixed kernel polynomials use the original CAP matrices. -/
namespace Thomson18.Marked.Box12
open Finset
noncomputable section

def B (r : Fin 19) : ℝ :=
  ∑ j : Fin 12, |(((endpoint r).force.getD j.val 0 : ℤ) : ℝ)/2^52|

def diag (r : Fin 19) (u : ℝ) :=
  ∑ k, bil r k (basis k u) (basis k u) * (1-u^2)^k.val

def numerator (r : Fin 19) (u : ℝ) := 1 - (1+u)*F r u

theorem F_bound (r : Fin 19) {u : ℝ} (hu : Interval u) : |F r u| ≤ B r :=
  have ht : |argument u| ≤ 1 := by
    unfold argument
    exact abs_le.mpr ⟨by linarith only [hu.1], by linarith only [hu.2]⟩
  by
    unfold F B
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (CAP.Wsos.abs_tV_le ht _)

theorem chord_sq {u : ℝ} (hu : Interval u) : (2-2*u) * chord u ^ 2 = 1 :=
  have ht : 0 < 2 - 2*u := by linarith only [hu.2]
  by rw [chord,inv_pow,Real.sq_sqrt ht.le,mul_inv_cancel₀ ht.ne']

theorem pair_eq (r : Fin 19) {u : ℝ} (hu : Interval u) :
    16*pairVal r u = numerator r u * chord u - 2*(legVal r u + diag r u) := by
  simp only [pairVal,root,kernels,Zonal.Q_diag,diag,numerator]
  linear_combination -(1+u)*F r u*chord u * chord_sq hu

theorem tangential {u v w : ℝ} (_hu : Interval u) (hv : Interval v)
    (h : 0 ≤ det u v w) : |w-u*v| ≤ 1 :=
  have h₂ : 0 ≤ 1-v^2 := by nlinarith only [hv.1,hv.2]
  have hl := mul_le_one₀ (sub_le_self 1 (sq_nonneg u)) h₂ (sub_le_self 1 (sq_nonneg v))
  have he : (w-u*v)^2 = (1-u^2)*(1-v^2) - det u v w := by unfold det; ring
  le_of_sq_le_sq (by rw [sq_abs,he,one_pow]; exact (sub_le_self _ h).trans hl) zero_le_one

structure Entry where
  A : ℝ
  D : ℝ
  ε : ℝ

def slack (r : Fin 19) (u : ℝ) (p : Entry) :=
  16*p.A + 2*(legVal r u + diag r u)

/-- Each entry is certified by polynomial inequalities only. -/
structure Valid (r : Fin 19) (u : ℝ) (p : Entry) : Prop where
  num : 0 ≤ numerator r u
  lower : (2-2*u) * (slack r u p)^2 ≤ numerator r u ^ 2
  pos : 0 ≤ p.D + p.ε
  lo : (2-2*u)^3 * (p.D-p.ε)^2 ≤ 1
  hi : 1 ≤ (2-2*u)^3 * (p.D+p.ε)^2

variable {r : Fin 19} {u v w : ℝ} {p q h : Entry}

theorem chord_nonneg (u : ℝ) : 0 ≤ chord u := inv_nonneg.mpr (Real.sqrt_nonneg _)

theorem estimate (hu : Interval u) (hp : Valid r u p) :
    p.A ≤ pairVal r u ∧ |chord u ^ 3 - p.D| ≤ p.ε :=
  have hd : 0 < 2-2*u := by linarith only [hu.2]
  have ha : (slack r u p)^2 ≤ (numerator r u * chord u)^2 :=
    (mul_le_mul_iff_right₀ hd).mp (hp.lower.trans_eq (by
      linear_combination -(numerator r u)^2 * chord_sq hu))
  have hb := le_of_sq_le_sq ha (mul_nonneg hp.num (chord_nonneg u))
  have hc : (2-2*u)^3 * (chord u^3)^2 = 1 := by
    rw [← pow_mul,mul_comm (3:ℕ),pow_mul,← mul_pow,chord_sq hu,one_pow]
  have h₁ := le_of_sq_le_sq
    ((mul_le_mul_iff_right₀ (pow_pos hd 3)).mp (hp.lo.trans_eq hc.symm))
    (pow_nonneg (chord_nonneg u) 3)
  have h₂ := le_of_sq_le_sq
    ((mul_le_mul_iff_right₀ (pow_pos hd 3)).mp (hc.trans_le hp.hi)) hp.pos
  ⟨by unfold slack at hb; linarith only [hb,pair_eq r hu],
    abs_le.mpr ⟨by linarith only [h₁], by linarith only [h₂]⟩⟩

theorem force_error (hu : Interval u) (hv : Interval v) (hd : 0 ≤ det u v w)
    (hp : Valid r u p) :
    F r v * (chord u ^ 3 * (w-v*u)) ≤ F r v * (p.D*(w-v*u)) + B r*p.ε :=
  have h₁ := mul_le_mul (F_bound r hv) (estimate hu hp).2 (abs_nonneg _)
    ((abs_nonneg _).trans (F_bound r hv))
  have h₂ := mul_le_of_le_one_right (show 0 ≤ |F r v| * |chord u^3-p.D| from
    mul_nonneg (abs_nonneg _) (abs_nonneg _)) (tangential hu hv hd)
  have he : |F r v * (chord u ^ 3 - p.D) * (w-u*v)| ≤ B r*p.ε := by
    simpa only [abs_mul] using h₂.trans h₁
  by linear_combination (abs_le.mp he).2

def cross (r : Fin 19) (u v w : ℝ) (p q : Entry) :=
  2 * (∑ k, kernels r k u v w) + F r u * (q.D*(w-u*v)) + F r v * (p.D*(w-v*u))

theorem cross_le (hu : Interval u) (hv : Interval v) (hd : 0 ≤ det u v w)
    (hp : Valid r u p) (hq : Valid r v q) :
    2 * root r u v w ≤ cross r u v w p q + B r*p.ε + B r*q.ε :=
  have hd' : 0 ≤ det v u w := hd.trans_eq (by unfold det; ring)
  by
    unfold root cross
    linear_combination force_error hu hv hd hp + force_error hv hu hd' hq

def minor (r : Fin 19) (u v w : ℝ) (p q h : Entry) :=
  p.A + q.A + h.A - 2 * B r * (p.ε + q.ε + h.ε) -
    (cross r u v w p q + cross r u w v p h + cross r v w u q h) -
    (b₀ r + τ r + (18 * legVal r 1)/816)

theorem minor_le (hu : Interval u) (hv : Interval v) (hw : Interval w) (hd : 0 ≤ det u v w)
    (hp : Valid r u p) (hq : Valid r v q) (hh : Valid r w h) :
    minor r u v w p q h ≤ L r u v w :=
  have hd₂ : 0 ≤ det u w v := hd.trans_eq (by unfold det; ring)
  have hd₃ : 0 ≤ det v w u := hd.trans_eq (by unfold det; ring)
  by
    unfold minor L
    linear_combination (estimate hu hp).1 + (estimate hv hq).1 + (estimate hw hh).1 +
      cross_le hu hv hd hp hq + cross_le hu hw hd₂ hp hh + cross_le hv hw hd₃ hq hh

/-- The multiplier can vary from leaf to leaf. -/
theorem table_suffices (hu : Interval u) (hv : Interval v) (hw : Interval w)
    (hd : 0 ≤ det u v w) (hp : Valid r u p) (hq : Valid r v q) (hh : Valid r w h)
    {c : ℝ} (hc : 0 ≤ c) (hs : c*det u v w ≤ minor r u v w p q h) :
    0 ≤ L r u v w :=
  (mul_nonneg hc hd).trans (hs.trans (minor_le hu hv hw hd hp hq hh))

#print axioms table_suffices
end
end Thomson18.Marked.Box12

