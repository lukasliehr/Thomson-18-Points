import T18.Basic

/-! The signed square-root coefficient test in §3.2.
The hypotheses on the weights and bounds are the interface to the
Bernstein expansion of a particular closed box. -/
namespace Thomson18.Marked
open scoped RealInnerProductSpace
open Finset
noncomputable section

namespace Leaf

def extremum (q c a b : ℝ) := if c ≤ q then a else b

def support (c a b l u : ℝ) :=
  if 0 ≤ c then l + a*b else u + (a+b)^2/4

/-- Secant if the radial multiplier is nonnegative, tangent otherwise. -/
theorem radial {l u a b z : ℝ} (ha : a ≤ z) (hb : z ≤ b)
    (hl : l ≤ z^2) (hu : z^2 ≤ u) (c : ℝ) :
    c * support c a b l u ≤ c * (z*(a+b)) :=
  if hc : 0 ≤ c then
    let hs : l + a*b ≤ z*(a+b) := by
      nlinarith only [hl, mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
    by simpa only [support, if_pos hc] using mul_le_mul_of_nonneg_left hs hc
  else
    let hs : z*(a+b) ≤ u + (a+b)^2/4 := by
      nlinarith only [hu, sq_nonneg (2*z-(a+b))]
    by simpa only [support, if_neg hc] using mul_le_mul_of_nonpos_left hs (le_of_not_ge hc)

theorem endpoint {a b z : ℝ} (ha : a ≤ z) (hb : z ≤ b) (q c : ℝ) :
    (q-c) * extremum q c a b ≤ (q-c) * z :=
  if hc : c ≤ q then
    by simpa only [extremum, if_pos hc] using mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hc)
  else
    by simpa only [extremum, if_neg hc] using
      mul_le_mul_of_nonpos_left hb (sub_nonpos.mpr (le_of_not_ge hc))

variable {ι : Type} [Fintype ι]

def avg (w f : ι → ℝ) := ∑ i, w i * f i

private theorem avg_support (w l u : ι → ℝ) (hw : ∑ i, w i = 1) (c a b : ℝ) :
    avg w (fun i => support c a b (l i) (u i)) = support c a b (avg w l) (avg w u) :=
  if hc : 0 ≤ c then by
    simp only [support, if_pos hc, avg, mul_add, sum_add_distrib, ← sum_mul, hw, one_mul]
  else by
    simp only [support, if_neg hc, avg, mul_add, sum_add_distrib, ← sum_mul, hw, one_mul]

private theorem avg_combo (w p q t : ι → ℝ) (hw : ∑ i, w i = 1) (c z d : ℝ) :
    avg w (fun i => (p i + (q i-c)*z)*d + c*t i) =
    (avg w p + (avg w q-c)*z)*d + c*avg w t :=
  let hs : avg w (fun i => c*t i) = c*avg w t :=
    (sum_congr rfl (fun i _ => mul_left_comm (w i) c (t i))).trans (mul_sum _ _ _).symm
  let e (i : ι) : w i * ((p i+(q i-c)*z)*d+c*t i) =
      (w i*p i+(w i*q i-w i*c)*z)*d+w i*(c*t i) := by ring
  by simp only [avg, e, sum_add_distrib, sum_sub_distrib, ← sum_mul, hw, one_mul,
    show (∑ i, w i*(c*t i)) = c*∑ i, w i*t i from hs]

theorem positive (w p q l u : ι → ℝ) (hw : ∑ i, w i = 1) (h0 : ∀ i, 0 ≤ w i)
    {a b z P Q : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (haz : a ≤ z) (hzb : z ≤ b)
    (hl : avg w l ≤ z^2) (hu : z^2 ≤ avg w u) (hp : avg w p ≤ P) (hq : avg w q ≤ Q)
    (c : ℝ)
    (test : ∀ i, 0 ≤ (p i + (q i-c)*extremum (q i) c a b)*(a+b) + c*support c a b (l i) (u i)) :
    0 ≤ P + Q*z :=
  let hd := add_pos_of_nonneg_of_pos ha hb
  let t := fun i => support c a b (l i) (u i)
  let ht : ∀ i, 0 ≤ (p i + (q i-c)*z)*(a+b) + c*t i := fun i =>
    (test i).trans <| add_le_add (mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (endpoint haz hzb _ _)) hd.le) le_rfl
  let hsum : 0 ≤ avg w (fun i => (p i + (q i-c)*z)*(a+b) + c*t i) :=
    sum_nonneg fun i _ => mul_nonneg (h0 i) (ht i)
  let hrad : c*avg w t ≤ c*(z*(a+b)) :=
    (congrArg (c*·) (avg_support w l u hw c a b)).trans_le (radial haz hzb hl hu c)
  let htotal : 0 ≤ (avg w p + avg w q*z)*(a+b) :=
    calc
      _ ≤ (avg w p + (avg w q-c)*z)*(a+b) + c*avg w t :=
        hsum.trans_eq (avg_combo w p q t hw c z _)
      _ ≤ (avg w p + (avg w q-c)*z)*(a+b) + c*(z*(a+b)) := add_le_add le_rfl hrad
      _ = _ := by ring
  (nonneg_of_mul_nonneg_left htotal hd).trans
    (add_le_add hp (mul_le_mul_of_nonneg_right hq (ha.trans haz)))

end Leaf
end
end Thomson18.Marked

