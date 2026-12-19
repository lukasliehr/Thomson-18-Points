import T18.GraphBoundsMixed

/-! For triangles with products at least .35 the squared norm of every
convex combination is at least 17/30, greater than .744 squared. -/
noncomputable section
namespace Thomson18.Crossing
open scoped RealInnerProductSpace
open Finset


private theorem narrow {a b c p q r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hp : 0.35 ≤ p) (hq : 0.35 ≤ q) (hr : 0.35 ≤ r) :
    17/30*(a+b+c)^2 ≤ a^2+b^2+c^2 + 2*(a*b*p + a*c*q + b*c*r) := by
  linarith only [sq_nonneg (a-b),sq_nonneg (b-c),sq_nonneg (a-c),
    mul_le_mul_of_nonneg_left hp (mul_nonneg ha hb),
    mul_le_mul_of_nonneg_left hq (mul_nonneg ha hc),
    mul_le_mul_of_nonneg_left hr (mul_nonneg hb hc)]

private theorem norm_three {x y z : Point} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    (a b c : ℝ) :
    ‖a • x + b • y + c • z‖^2 = a^2+b^2+c^2 + 2*(a*b*⟪x,y⟫ + a*c*⟪x,z⟫ + b*c*⟪y,z⟫) := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq x, real_inner_self_eq_norm_sq y,
    real_inner_self_eq_norm_sq z, real_inner_comm x y, real_inner_comm x z, real_inner_comm y z,
    hx,hy,hz] <;> ring

private theorem cone_bound {u x y z : Point} {d a b c : ℝ}
    (hu : ‖u‖ = 1) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hx : ⟪u,x⟫ ≤ 0.744) (hy : ⟪u,y⟫ ≤ 0.744) (hz : ⟪u,z⟫ ≤ 0.744)
    (he : d • u = a • x + b • y + c • z) : d ≤ 0.744*(a+b+c) :=
  calc
    _ = ⟪u,d • u⟫ := by rw [real_inner_smul_right,real_inner_self_eq_norm_sq,hu,one_pow,mul_one]
    _ = a*⟪u,x⟫ + b*⟪u,y⟫ + c*⟪u,z⟫ := by
      simp only [he,inner_add_right,real_inner_smul_right]
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hx ha,
      mul_le_mul_of_nonneg_left hy hb, mul_le_mul_of_nonneg_left hz hc]

theorem no_cone {u x y z : Point} {d a b c : ℝ}
    (hu : ‖u‖ = 1) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    (hd : 0 ≤ d) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hp : 0 < d ∨ 0 < a+b+c)
    (hux : ⟪u,x⟫ ≤ 0.744) (huy : ⟪u,y⟫ ≤ 0.744) (huz : ⟪u,z⟫ ≤ 0.744)
    (hxy : 0.35 ≤ ⟪x,y⟫) (hxz : 0.35 ≤ ⟪x,z⟫) (hyz : 0.35 ≤ ⟪y,z⟫) :
    d • u ≠ a • x + b • y + c • z :=
  fun he =>
    have ht := cone_bound hu ha hb hc hux huy huz he
    have hp' : 0 < a+b+c := hp.elim (fun h => by linarith only [ht,h]) id
    have hhi := pow_le_pow_left₀ hd ht 2
    have hlo := (narrow ha hb hc hxy hxz hyz).trans_eq (norm_three hx hy hz a b c).symm
    have heq : ‖a • x + b • y + c • z‖^2 = d^2 := by
      rw [← he,norm_smul,Real.norm_eq_abs,hu,mul_one,sq_abs]
    by linarith only [hhi,hlo,heq,sq_pos_of_pos hp']

end Thomson18.Crossing

