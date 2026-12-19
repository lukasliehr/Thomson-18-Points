import T18.GapDefs

/-! The exact frame for the four squares and two poles. -/
noncomputable section
namespace Thomson18.Gap
open scoped RealInnerProductSpace
open Finset

private theorem sum_labels (f : Label → ℝ) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 := by
  simp [Label, Fin.sum_univ_succ, ← add_assoc]

private theorem dot_xyz (x y : Point) :
    ⟪x,y⟫ = x 0*y 0 + x 1*y 1 + x 2*y 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

private theorem norm_xyz (z : Point) :
    ‖z‖^2 = z 0^2 + z 1^2 + z 2^2 := by
  rw [← real_inner_self_eq_norm_sq, dot_xyz, sq, sq, sq]

set_option maxHeartbeats 800000 in
private theorem frame_eval {a b : ℝ} (ha : a^2 ≤ 1) (hb : b^2 ≤ 1) (z : Point) :
    (∑ i, ⟪rings a b i, z⟫^2) =
      (8 - 4*(a^2+b^2))*(z 0^2 + z 1^2) + (2 + 8*(a^2+b^2))*z 2^2 :=
  let u := Real.sqrt (1-a^2)
  let v := Real.sqrt ((1-b^2)/2)
  let w := Real.sqrt (1-b^2)
  let t := Real.sqrt ((1-a^2)/2)
  let hu : u^2 = 1-a^2 := Real.sq_sqrt (sub_nonneg.mpr ha)
  let hv : v^2 = (1-b^2)/2 := Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hb) (by norm_num))
  let hw : w^2 = 1-b^2 := Real.sq_sqrt (sub_nonneg.mpr hb)
  let ht : t^2 = (1-a^2)/2 := Real.sq_sqrt (div_nonneg (sub_nonneg.mpr ha) (by norm_num))
  let expanded : ℝ :=
    (0*z 0 + 0*z 1 + 1*z 2)^2 +
    (0*z 0 + 0*z 1 + (-1)*z 2)^2 +
    (u*z 0 + 0*z 1 + a*z 2)^2 +
    (0*z 0 + u*z 1 + a*z 2)^2 +
    (-u*z 0 + 0*z 1 + a*z 2)^2 +
    (0*z 0 + (-u)*z 1 + a*z 2)^2 +
    (v*z 0 + v*z 1 + b*z 2)^2 +
    (-v*z 0 + v*z 1 + b*z 2)^2 +
    (-v*z 0 + (-v)*z 1 + b*z 2)^2 +
    (v*z 0 + (-v)*z 1 + b*z 2)^2 +
    (w*z 0 + 0*z 1 + (-b)*z 2)^2 +
    (0*z 0 + w*z 1 + (-b)*z 2)^2 +
    (-w*z 0 + 0*z 1 + (-b)*z 2)^2 +
    (0*z 0 + (-w)*z 1 + (-b)*z 2)^2 +
    (t*z 0 + t*z 1 + (-a)*z 2)^2 +
    (-t*z 0 + t*z 1 + (-a)*z 2)^2 +
    (-t*z 0 + (-t)*z 1 + (-a)*z 2)^2 +
    (t*z 0 + (-t)*z 1 + (-a)*z 2)^2
  calc
    _ = expanded := by
      simp only [dot_xyz, sum_labels]
      rfl
    _ = (2*u^2 + 4*v^2 + 2*w^2 + 4*t^2)*(z 0^2 + z 1^2) + (2+8*(a^2+b^2))*z 2^2 := by
      dsimp only [expanded]
      ring
    _ = _ := by
      rw [hu, hv, hw, ht]
      ring

/-- The frame bound in Certificate 10.1 holds even on the full height rectangle. -/
theorem frame_rings {a b : ℝ} (ha : 675/1000 ≤ a ∧ a ≤ 676/1000)
    (hb : 203/1000 ≤ b ∧ b ≤ 204/1000) : Frame (rings a b) :=
  let ha' : a^2 ≤ 1 := by nlinarith [ha.1, ha.2]
  let hb' : b^2 ≤ 1 := by nlinarith [hb.1, hb.2]
  let hxy : 595/100 ≤ 8 - 4*(a^2+b^2) := by nlinarith [ha.1, ha.2, hb.1, hb.2]
  let hz : 595/100 ≤ 2 + 8*(a^2+b^2) := by nlinarith [ha.1, hb.1]
  fun z => calc
    _ = 595/100 * (z 0^2 + z 1^2) + 595/100 * z 2^2 := by rw [norm_xyz, mul_add]
    _ ≤ (8 - 4*(a^2+b^2))*(z 0^2 + z 1^2) + (2 + 8*(a^2+b^2))*z 2^2 :=
      add_le_add (mul_le_mul_of_nonneg_right hxy (add_nonneg (sq_nonneg _) (sq_nonneg _)))
        (mul_le_mul_of_nonneg_right hz (sq_nonneg _))
    _ = _ := (frame_eval ha' hb' z).symm

end Thomson18.Gap

