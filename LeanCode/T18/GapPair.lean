import T18.GapRotation
import T18.GapScalar

/-! Tangent projection and lower support for one pair (§10.2). -/
noncomputable section
namespace Thomson18.Gap
open scoped RealInnerProductSpace
open Finset

theorem radial {x d : Point} (hx : ‖x‖ = 1) (hxd : ‖x+d‖ = 1) :
    ⟪x, d⟫ = -‖d‖^2/2 :=
  let h₁ : (1:ℝ)^2 = 1^2 + 2*⟪x,d⟫ + ‖d‖^2 := by
    simpa only [hx, hxd] using norm_add_sq_real x d
  by linarith only [h₁]

private theorem proj_norm {x y : Point} {s : ℝ}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hs : ⟪x, y⟫ = s) :
    ‖x - s • y‖ = Real.sqrt (1-s^2) :=
  let he : ‖x - s • y‖^2 = 1-s^2 := calc
    _ = 1^2 - 2*(s*s) + s^2 := by
      rw [norm_sub_sq_real, hx, real_inner_smul_right, hs, norm_smul, hy, mul_one,
        Real.norm_eq_abs, sq_abs]
    _ = _ := by ring
  (Real.sqrt_sq (norm_nonneg _)).symm.trans (congrArg Real.sqrt he)

private theorem project {x y e : Point} {s : ℝ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hs : ⟪x, y⟫ = s) (hye : ‖y+e‖ = 1) :
    -(Real.sqrt (1-s^2) * ‖e‖) - s*‖e‖^2/2 ≤ ⟪x,e⟫ :=
  let h₁ : -(Real.sqrt (1-s^2) * ‖e‖) ≤ ⟪x,e⟫ - s * (-‖e‖^2 / 2) := by
    simpa only [proj_norm hx hy hs, inner_sub_left, real_inner_smul_left, radial hy hye]
      using (abs_le.mp (abs_real_inner_le_norm (x - s • y) e)).1
  by linarith only [h₁]

private theorem linear_estimate {s p q : ℝ}
    (hs : 0 ≤ 1-s^2) (hr : p^2 + q^2 ≤ (1/80:ℝ)^2) :
    Real.sqrt (1-s^2) * (p+q) ≤ 1/80 * Real.sqrt (2*(1-s^2)) :=
  let hpq : (p+q)^2 ≤ 2*(1/80:ℝ)^2 := by nlinarith [sq_nonneg (p-q)]
  let h₂ : 0 ≤ 2*(1-s^2) := mul_nonneg (by norm_num) hs
  let h₃ : Real.sqrt (1-s^2) * (p+q) ≤ Real.sqrt ((1/80:ℝ)^2 * (2*(1-s^2))) :=
    Real.le_sqrt_of_sq_le <| calc
      _ = (1-s^2) * (p+q)^2 := by rw [mul_pow, Real.sq_sqrt hs]
      _ ≤ (1-s^2) * (2*(1/80:ℝ)^2) := mul_le_mul_of_nonneg_left hpq hs
      _ = _ := by ring
  h₃.trans_eq (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)])

private theorem support_radius {x y d e : Point}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxd : ‖x+d‖ = 1) (hye : ‖y+e‖ = 1)
    (hr : ‖d‖^2 + ‖e‖^2 ≤ (1/80:ℝ)^2) :
    -h ⟪x,y⟫ ≤ ⟪x,e⟫ + ⟪y,d⟫ + ⟪d,e⟫ :=
  let s := ⟪x,y⟫
  let hs : 0 ≤ 1-s^2 := sub_nonneg.mpr (by simpa [hx, hy] using inner_sq_bound x y)
  let hd := project hy hx (real_inner_comm x y) hxd
  let he := project hx hy (rfl : ⟪x,y⟫ = s) hye
  let hm := linear_estimate hs hr
  let hq := (abs_le.mp (abs_real_inner_le_norm d e)).1
  let ha := mul_le_mul_of_nonneg_right (le_abs_self s)
    (add_nonneg (sq_nonneg ‖d‖) (sq_nonneg ‖e‖))
  let hb := mul_le_mul_of_nonneg_left hr (show 0 ≤ 1+|s| by positivity)
  show -(1/80 * Real.sqrt (2*(1-s^2)) + (1+|s|) * (1/80)^2 / 2) ≤ _ from by
    linarith only [hd, he, hm, hq, ha, hb, sq_nonneg (‖d‖ - ‖e‖)]

private theorem shifted_chord {x y d e : Point}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxd : ‖x+d‖ = 1) (hye : ‖y+e‖ = 1) :
    ‖x+d-(y+e)‖^2 = ‖x-y‖^2 - 2*(⟪x,e⟫ + ⟪y,d⟫ + ⟪d,e⟫) := by
  simp only [norm_sub_sq_real, hxd, hye, hx, hy, inner_add_left, inner_add_right,
    real_inner_comm y d]
  ring

/-- Pairwise lower support, including the antipodal case. -/
theorem pair_support {x y d e : Point}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxd : ‖x+d‖ = 1) (hye : ‖y+e‖ = 1)
    (hxy : x ≠ y) (hde : x+d ≠ y+e)
    (hr : ‖d‖^2 + ‖e‖^2 ≤ (1/80:ℝ)^2) :
    (⟪x,e⟫ + ⟪y,d⟫ + ⟪d,e⟫) / ‖x-y‖^3 +
      b ⟪x,y⟫ ‖x-y‖ * (⟪x,e⟫ + ⟪y,d⟫)^2 - 240*⟪d,e⟫^2 ≤
      ‖x+d-(y+e)‖⁻¹ - ‖x-y‖⁻¹ :=
  let ht := shifted_chord hx hy hxd hye
  let hh := support_radius hx hy hxd hye hr
  let hv : ‖x+d-(y+e)‖ ≤ V ⟪x,y⟫ ‖x-y‖ :=
    Real.le_sqrt_of_sq_le (by linarith only [ht, hh])
  scalar_support (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))
    (norm_pos_iff.mpr (sub_ne_zero.mpr hde)) ht hv

end Thomson18.Gap

