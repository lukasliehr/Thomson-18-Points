import T18.GraphBoundsMixed

/-! A mixed crossing can be witnessed by any equality of positive
linear combinations of the two pairs. Normalizing the coefficients
gives the signed weights of the C04 calculation. -/
noncomputable section
namespace Thomson18.Crossing
open scoped RealInnerProductSpace
open Finset


private theorem coeff {a b : ℝ} (h : 0 < a+b) :
    (1+(a-b)/(a+b))/2 = (a+b)⁻¹*a ∧ (1-(a-b)/(a+b))/2 = (a+b)⁻¹*b :=
  ⟨by field_simp; ring, by field_simp; ring⟩

private theorem blend_as_sum {a b : ℝ} (h : 0 < a+b) (x y : Point) :
    blend x y ((a-b)/(a+b)) = (a+b)⁻¹ • (a • x + b • y) := by
  rw [blend,(coeff h).1,(coeff h).2,smul_add,smul_smul,smul_smul]

private theorem ratio_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : 0 < a+b) :
    |(a-b)/(a+b)| ≤ 1 :=
  abs_le.mpr ⟨(le_div_iff₀ h).mpr (by linarith), (div_le_iff₀ h).mpr (by linarith)⟩

private theorem ray_symm (v : Point) (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    ‖s • v‖ • (r • v) = ‖r • v‖ • (s • v) := by
  simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg hr, abs_of_nonneg hs,smul_smul] <;>
    congr 1 <;> ring

theorem positive_crossing {x y z w : Point} {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hab : 0 < a+b) (hcd : 0 < c+d) (he : a • x + b • y = c • z + d • w) :
    ∃ A B : ℝ, |A| ≤ 1 ∧ |B| ≤ 1 ∧ crossAt x y z w A B :=
  ⟨_,_,ratio_le ha hb hab,ratio_le hc hd hcd,
    by rw [crossAt,blend_as_sum hab,blend_as_sum hcd,he]
       exact ray_symm _ _ _ (inv_pos.mpr hab).le (inv_pos.mpr hcd).le⟩

theorem uncross {Y : Configuration} (hn : Noncrossing Y) {i j k l : Label}
    (hij : i ≠ j) (hkl : k ≠ l) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l)
    (hp : 0.35 ≤ ⟪Y i,Y j⟫) (hq : 0.37 ≤ ⟪Y k,Y l⟫) {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hab : 0 < a+b) (hcd : 0 < c+d) :
    a • Y i + b • Y j ≠ c • Y k + d • Y l :=
  fun he =>
    let ⟨A,B,ha',hb',h⟩ := positive_crossing ha hb hc hd hab hcd he
    hn i j k l hij hkl hik hil hjk hjl hp hq A B ha' hb' h

end Thomson18.Crossing

