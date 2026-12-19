import T18.DrawingCrossing
import T18.DrawingAngles

/-!
For a common neighbour x define its coordinate as half the difference
of its two signed angles. The two orientations use opposite normals.
A reversal of order would give a crossing by the projection identity.
Consequently distances in this one real coordinate equal the average
of the unsigned angular gaps.
-/

noncomputable section
namespace Thomson18.Drawing.Lens
open Real
open scoped RealInnerProductSpace

structure Inside (u v x : Point) : Prop where
  hu : ‖u‖ = 1
  hv : ‖v‖ = 1
  hx : ‖x‖ = 1
  p : NearSide ⟪u,x⟫
  q : NearSide ⟪v,x⟫
  t : ⟪u,v⟫ < 0.37

def length (u v x : Point) := rad ⟪u,v⟫ * rad ⟪u,x⟫
def az (u v x : Point) :=
  signed (forward u v x / length u v x) (depth u v x / length u v x)
def coord (u v x : Point) := (az u v x - az v u x)/2

variable {u v x y : Point}

theorem Inside.rev (h : Inside u v x) : Inside v u x :=
  ⟨h.hv,h.hu,h.hx,h.q,h.p,(real_inner_comm u v).trans_lt h.t⟩

theorem Inside.direction (h : Inside u v x) : 0 < forward u v x :=
  h.p.direction h.q h.t

theorem Inside.squares (h : Inside u v x) :
    forward u v x ^ 2 + depth u v x ^ 2 = (1 - ⟪u,v⟫^2) * (1 - ⟪u,x⟫^2) := by
  simpa only [sq,real_inner_self_eq_norm_sq,h.hx,one_mul]
    using polar_product h.hu h.hv x x

theorem Inside.radial (h : Inside u v x) : 0 < 1 - ⟪u,v⟫ ^ 2 :=
  pos_of_mul_pos_left (((add_pos_of_pos_of_nonneg
    (pow_pos h.direction 2) (sq_nonneg (depth u v x))).trans_eq h.squares)) h.p.sq.le

theorem Inside.lenpos (h : Inside u v x) : 0 < length u v x :=
  mul_pos (sqrt_pos.mpr h.radial) h.p.pos

theorem Inside.trig (h : Inside u v x) :
    cos (az u v x) = forward u v x / length u v x ∧
    sin (az u v x) = depth u v x / length u v x :=
  have hlength : length u v x ^ 2 = (1 - ⟪u,v⟫^2) * (1 - ⟪u,x⟫^2) := by
    rw [length, rad, rad, mul_pow, sq_sqrt h.radial.le, sq_sqrt h.p.sq.le]
  signed_trig (div_pos h.direction h.lenpos) (by
    rw [div_pow, div_pow, ← add_div, h.squares, ← hlength,div_self (pow_pos h.lenpos 2).ne'])

theorem Inside.acute (h : Inside u v x) : Acute (az u v x) :=
  signed_acute (div_pos h.direction h.lenpos) _

theorem Inside.abs_coord (h : Inside u v x) : |coord u v x| ≤ β :=
  have hr : Acute (-az v u x) := ⟨neg_lt_neg h.rev.acute.2, by linarith [h.rev.acute.1]⟩
  have hm : 2 * (37/137) ≤ cos (az u v x) + cos (-az v u x) := by
    rw [cos_neg,h.trig.1,h.rev.trig.1,forward,forward,length,length,real_inner_comm u v]
    exact mean_bound h.p h.q h.t h.radial
  by simpa only [coord,sub_eq_add_neg] using mean_le h.acute hr hm

theorem Inside.gap_cos (hx : Inside u v x) (hy : Inside u v y) :
    cos (az u v x - az u v y) = (⟪x,y⟫-⟪u,x⟫*⟪u,y⟫)/(rad ⟪u,x⟫ * rad ⟪u,y⟫) := by
  rw [cos_sub,hx.trig.1,hy.trig.1,hx.trig.2,hy.trig.2,div_mul_div_comm,
    div_mul_div_comm,← add_div,polar_product hx.hu hx.hv,length,length,
    mul_mul_mul_comm (rad ⟪u,v⟫) (rad ⟪u,x⟫), ← sq,show (rad ⟪u,v⟫)^2 = 1-⟪u,v⟫^2 from sq_sqrt hx.radial.le]
  exact mul_div_mul_left _ _ hx.radial.ne'

theorem Inside.near (hx : Inside u v x) (hy : Inside u v y) (hz : ⟪x,y⟫ ≤ 0.744) :
    β/2 < |az u v x - az u v y| :=
  lower_distance (by linarith [β_lt,pi_pos]) <|
    (hx.gap_cos hy).trans_lt <| lt_trans
      ((div_lt_iff₀ (mul_pos hx.p.pos hy.p.pos)).mpr <|
        lt_of_le_of_lt (sub_le_sub hz le_rfl) (near_gap hx.p hy.p)) cos_half_gt

theorem Inside.far (hx : Inside u v x) (hy : Inside u v y) (hz : ⟪x,y⟫ < 0.37) :
    β < |az u v x - az u v y| :=
  lower_distance (by linarith [β_lt,pi_pos]) <|
    (hx.gap_cos hy).trans_lt <| lt_of_lt_of_eq
      ((div_lt_iff₀ (mul_pos hx.p.pos hy.p.pos)).mpr <|
        lt_of_lt_of_le ((sub_lt_sub_iff_right _).mpr hz) (far_gap hx.p hy.p)) cos_β.symm

theorem Inside.ordered (hx : Inside u v x) (hy : Inside u v y)
    (h : az u v x < az u v y) :
    0 < depth u v y * forward u v x - forward u v y * depth u v x :=
  have hs := sine_order hx.acute hy.acute h
  by
    rw [hx.trig.1,hy.trig.1,hx.trig.2,hy.trig.2,div_mul_div_comm,div_mul_div_comm,← sub_div] at hs
    simpa only [zero_mul] using (lt_div_iff₀ (mul_pos hy.lenpos hx.lenpos)).mp hs


theorem Inside.no_reversal (hx : Inside u v x) (hy : Inside u v y)
    (h₁ : ¬ Meets u x v y) (h₂ : ¬ Meets u y v x)
    (ha : az u v x < az u v y) : az v u y ≤ az v u x :=
  le_of_not_gt fun hb =>
    have hg : 0 < depth u v x * forward v u y - forward v u x * depth u v y :=
      by linarith only [show 0 < -depth u v y * forward v u x - forward v u y * -depth u v x
        by simpa only [depth_swap u v] using hx.rev.ordered hy.rev hb]
    (incompatible hx.hu hx.hv hx.radial hx.direction hy.direction hx.rev.direction
      hy.rev.direction (hx.ordered hy ha) hg).elim h₁ h₂

theorem Inside.dist (hx : Inside u v x) (hy : Inside u v y)
    (h₁ : ¬ Meets u x v y) (h₂ : ¬ Meets u y v x) (hz : ⟪x,y⟫ ≤ 0.744) :
    |coord u v x - coord u v y| =
      (|az u v x - az u v y| + |az v u x - az v u y|)/2 :=
  have hn : az u v x ≠ az u v y := fun he =>
    have h := hx.near hy hz
    h.not_ge (by rw [he,sub_self,abs_zero]; linarith [β_nonneg])
  (lt_or_gt_of_ne hn).elim
    (fun h =>
      have h' := hx.no_reversal hy h₁ h₂ h
      have hc : coord u v x < coord u v y := by unfold coord; linarith only [h,h']
      by
        rw [abs_of_neg (sub_neg.mpr hc),abs_of_neg (sub_neg.mpr h),abs_of_nonneg (sub_nonneg.mpr h')]
        unfold coord
        ring)
    (fun h =>
      have h' := hy.no_reversal hx h₂ h₁ h
      have hc : coord u v y < coord u v x := by unfold coord; linarith only [h,h']
      by
        rw [abs_of_pos (sub_pos.mpr hc),abs_of_pos (sub_pos.mpr h),abs_of_nonpos (sub_nonpos.mpr h')]
        unfold coord
        ring)

end Thomson18.Drawing.Lens

