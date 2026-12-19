import T18.GeometryDet
import T18.GraphBoundsMixed

/-! A06. An algebraic alternative to central projection and the Jordan
curve argument. Positive rays through convex combinations give exactly
the mixed crossings excluded by C04. -/

noncomputable section
namespace Thomson18.Drawing.Lens
open Thomson18.Geometry Thomson18.Crossing
open scoped RealInnerProductSpace

def forward (u v x : Point) : ℝ := ⟪v,x⟫ - ⟪u,v⟫ * ⟪u,x⟫
def depth (u v x : Point) : ℝ := det x u v

private theorem third (x y z : ℝ) : ![x,y,z] 2 = z := rfl

theorem vec1 (x y u v : Point) :
    det x y (vec u v) = ⟪u,x⟫*⟪v,y⟫ - ⟪v,x⟫*⟪u,y⟫ := by
  simp only [det,inner_xyz,vec,WithLp.ofLp_toLp,Matrix.cons_val_zero,Matrix.cons_val_one,third]
  ring

theorem vec2 (x y u v : Point) :
    det x (vec u v) y = ⟪v,x⟫*⟪u,y⟫ - ⟪u,x⟫*⟪v,y⟫ := by
  have h : det x (vec u v) y = -det x y (vec u v) := by unfold det; ring
  rw [h,vec1,neg_sub]

theorem project {u v : Point} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (w x : Point) :
    (1-⟪u,v⟫^2)*⟪w,x⟫ =
    forward v u x * ⟪w,u⟫ + forward u v x * ⟪w,v⟫ + depth u v x * depth u v w :=
  have h := cramer w x u v (vec u v)
  by
    rw [vec1,vec1,vec2,real_inner_comm (vec u v) w,cross_dot,
      real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,hu,hv,real_inner_comm u v] at h
    simpa [forward, depth, real_inner_comm u v, sq, mul_comm] using h

theorem polar_product {u v : Point} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (x y : Point) :
    forward u v x * forward u v y + depth u v x * depth u v y =
      (1-⟪u,v⟫^2)*(⟪x,y⟫ - ⟪u,x⟫*⟪u,y⟫) :=
  have h := project hu hv y x
  by
    simp only [forward, real_inner_comm u v,real_inner_comm u y,real_inner_comm v y,real_inner_comm x y] at h ⊢
    linarith only [h]

theorem depth_swap (u v x : Point) : depth v u x = -depth u v x := by
  unfold depth det
  ring

def ratio (a b : ℝ) := (a-b)/(a+b)

theorem ratio_ok {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : |ratio a b| ≤ 1 :=
  have h := add_pos ha hb
  abs_le.mpr ⟨(le_div_iff₀ h).mpr (by linarith), (div_le_iff₀ h).mpr (by linarith)⟩

theorem ray {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (u x : Point) :
    (a+b) • blend u x (ratio a b) = a • u + b • x :=
  have h : a+b ≠ 0 := (add_pos ha hb).ne'
  have hs : (a+b) * ratio a b = a-b := mul_div_cancel₀ _ h
  by
    rw [blend, smul_add, smul_smul, smul_smul,
      show (a+b) * ((1 + ratio a b) / 2) = a by linarith only [hs],
      show (a+b) * ((1 - ratio a b) / 2) = b by linarith only [hs]]

theorem ray_eq {x y : Point} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (he : a • x = b • y) : ‖y‖ • x = ‖x‖ • y :=
  have hn := congrArg norm he
  have eq : a * ‖x‖ = b * ‖y‖ := by simpa [norm_smul,Real.norm_of_nonneg ha.le,Real.norm_of_nonneg hb.le] using hn
  have hg := congrArg (fun z : Point => ‖y‖ • z) he
  by
    simp only [smul_smul] at hg
    exact (inv_smul_smul₀ ha.ne' (‖y‖ • x)).symm.trans <|
      (congrArg (a⁻¹ • ·) (show a • (‖y‖ • x) = a • (‖x‖ • y) by
        rw [smul_smul, smul_smul, eq, mul_comm a, mul_comm b, hg])).trans (inv_smul_smul₀ ha.ne' _)

theorem cross_ray {u v x y : Point} {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (he : a • u + b • x = c • v + d • y) :
    crossAt u x v y (ratio a b) (ratio c d) :=
  ray_eq (add_pos ha hb) (add_pos hc hd) ((ray ha hb u x).trans (he.trans (ray hc hd v y).symm))


def Meets (u x v y : Point) : Prop :=
  ∃ a b : ℝ, |a| ≤ 1 ∧ |b| ≤ 1 ∧ crossAt u x v y a b

set_option maxHeartbeats 700000 in
theorem incompatible {u v x y : Point} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (ht : 0 < 1 - ⟪u,v⟫^2)
    (fx : 0 < forward u v x) (fy : 0 < forward u v y)
    (rx : 0 < forward v u x) (ry : 0 < forward v u y)
    (h₁ : 0 < depth u v y * forward u v x - forward u v y * depth u v x)
    (h₂ : 0 < depth u v x * forward v u y - forward v u x * depth u v y) :
    Meets u x v y ∨ Meets u y v x :=
  let a := depth u v x * forward v u y - forward v u x * depth u v y
  let b := depth u v y * forward u v x - forward u v y * depth u v x
  let r := 1 - ⟪u,v⟫^2
  have hx (w : Point) := congrArg (depth u v y * ·) (project hu hv w x)
  have hy (w : Point) := congrArg (depth u v x * ·) (project hu hv w y)
  if hp : 0 < depth u v x then
    have hq : 0 < depth u v y := pos_of_mul_pos_left
      ((mul_pos fy hp).trans (sub_pos.mp h₁)) fx.le
    have hm : a • u + (depth u v y * r) • x = b • v + (depth u v x * r) • y :=
      ext_inner_left ℝ fun w => by
        simp only [inner_add_right,real_inner_smul_right,a,b,r]
        linarith only [hx w,hy w]
    Or.inl ⟨_,_,ratio_ok h₂ (mul_pos hq ht),ratio_ok h₁ (mul_pos hp ht),
      cross_ray h₂ (mul_pos hq ht) h₁ (mul_pos hp ht) hm⟩
  else
    have hq : depth u v y < 0 := neg_of_mul_neg_right
      ((sub_pos.mp h₂).trans_le (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hp) ry.le)) rx.le
    have hn : depth u v x < 0 := neg_of_mul_neg_right
      ((sub_pos.mp h₁).trans (mul_neg_of_neg_of_pos hq fx)) fy.le
    have hm : a • u + (-depth u v x * r) • y = b • v + (-depth u v y * r) • x :=
      ext_inner_left ℝ fun w => by
        simp only [inner_add_right,real_inner_smul_right,a,b,r]
        linarith only [hx w,hy w]
    Or.inr ⟨_,_,ratio_ok h₂ (mul_pos (neg_pos.mpr hn) ht),ratio_ok h₁ (mul_pos (neg_pos.mpr hq) ht),
      cross_ray h₂ (mul_pos (neg_pos.mpr hn) ht) h₁ (mul_pos (neg_pos.mpr hq) ht) hm⟩

end Thomson18.Drawing.Lens
