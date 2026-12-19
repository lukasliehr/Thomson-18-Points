import T18.MarkedNormal

/-! Real coordinates of both anchor phases, including the normal sign. -/
namespace Thomson18.Marked
open scoped RealInnerProductSpace
open Finset
noncomputable section

open scoped ComplexConjugate

set_option maxHeartbeats 2000000 in
private theorem mixed_cross (x y z w : Point) :
    ⟪cross x y,z⟫*⟪cross x y,w⟫ =
      (⟪x,x⟫*⟪y,y⟫-⟪x,y⟫^2)*⟪z,w⟫ - ⟪y,y⟫*⟪x,z⟫*⟪x,w⟫ -
      ⟪x,x⟫*⟪y,z⟫*⟪y,w⟫ + ⟪x,y⟫*(⟪x,z⟫*⟪y,w⟫+⟪y,z⟫*⟪x,w⟫) := by
  rw [cross_dot, cross_dot]
  simp only [Zonal.point_dot]
  ring

private theorem cross_rev (x y z : Point) : ⟪cross y x,z⟫ = -⟪cross x y,z⟫ := by
  rw [cross_dot, cross_dot]
  ring

theorem dt_sq {Y : Configuration} (hy : Admissible Y) (i j : Label) :
    dt Y i j ^ 2 = 1 - ⟪Y i,Y j⟫^2 :=
  let h : |⟪Y i,Y j⟫| ≤ 1 := by simpa [hy.2] using abs_real_inner_le_norm (Y i) (Y j)
  Real.sq_sqrt (by nlinarith [sq_abs ⟪Y i,Y j⟫,abs_nonneg ⟪Y i,Y j⟫])

theorem dt_rev (Y : Configuration) (i j : Label) : dt Y j i = dt Y i j := by
  rw [dt, dt, real_inner_comm (Y i) (Y j)]

private theorem product_normal {Y : Configuration} {i j : Label} (hd : 0 < dt Y i j)
    (z w : Point) :
    dt Y i j ^ 2 * (⟪orient Y i j,z⟫*⟪orient Y i j,w⟫) =
      ⟪cross (Y i) (Y j),z⟫*⟪cross (Y i) (Y j),w⟫ :=
  let he : dt Y i j ^ 2 * (⟪unitNormal Y i j,z⟫*⟪unitNormal Y i j,w⟫) =
      ⟪cross (Y i) (Y j),z⟫*⟪cross (Y i) (Y j),w⟫ := by
    simp only [unitNormal, real_inner_smul_left]
    field_simp
  by simp only [orient]; split <;> simp only [inner_neg_left, neg_mul_neg,he]

private theorem pair_component {Y : Configuration} (hy : Admissible Y)
    {i j : Label} (hd : 0 < dt Y i j) {n : Point}
    (hn : ∀ z w, dt Y i j ^ 2 * (⟪n,z⟫*⟪n,w⟫) =
      ⟪cross (Y i) (Y j),z⟫*⟪cross (Y i) (Y j),w⟫) (u v : Label) :
    (conj (anchorAngle Y n i j u) * anchorAngle Y n i j v).re =
      ⟪Y u,Y v⟫ - ⟪Y i,Y u⟫ * ⟪Y i,Y v⟫ :=
  have hh := (hn (Y u) (Y v)).trans (mixed_cross (Y i) (Y j) (Y u) (Y v))
  by
    simp only [real_inner_self_eq_norm_sq, hy.2, one_pow, one_mul] at hh
    simp only [anchorAngle, Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add]
    field_simp
    linear_combination hh - (⟪Y u,Y v⟫ - ⟪Y i,Y u⟫*⟪Y i,Y v⟫) * dt_sq hy i j

theorem phase_re {Y : Configuration} (hy : Admissible Y) {a b : Label}
    (hd : 0 < dt Y a b) (i u v : Label) :
    (conj (phases Y hy a b i u) * phases Y hy a b i v).re =
      ⟪Y u,Y v⟫ - ⟪Y i,Y u⟫*⟪Y i,Y v⟫ :=
  if hi : i = a then by
    simpa only [phases, hi, if_true] using
      pair_component hy hd (n := orient Y a b) (product_normal hd) u v
  else if hj : i = b then
    let hd' : 0 < dt Y b a := hd.trans_eq (dt_rev Y a b).symm
    let hr (z w : Point) : dt Y b a ^ 2 * (⟪orient Y a b,z⟫*⟪orient Y a b,w⟫) =
        ⟪cross (Y b) (Y a),z⟫*⟪cross (Y b) (Y a),w⟫ := by
      rw [dt_rev Y a b, cross_rev (Y a) (Y b) z, cross_rev (Y a) (Y b) w,
        neg_mul_neg, product_normal hd]
    by simpa only [phases, hj, if_true, if_neg (show b ≠ a from hj ▸ hi)] using
      pair_component hy hd' (n := orient Y a b) hr u v
  else
    let hR := Labelled.north (hy.2 i)
    by simpa only [phases,if_neg hi,if_neg hj,hR.choose_spec,hR.choose.inner_map_map]
      using Zonal.az_hr (hR.choose (Y u)) (hR.choose (Y v))

theorem phase_norm {Y : Configuration} (hy : Admissible Y) {a b : Label}
    (hd : 0 < dt Y a b) (i u : Label) :
    (phases Y hy a b i u).normSq = 1-⟪Y i,Y u⟫^2 :=
  let h := phase_re hy hd i u u
  by simpa only [Complex.normSq_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    neg_mul, sub_neg_eq_add, real_inner_self_eq_norm_sq, hy.2, one_mul, sq] using h

theorem phase_Q {Y : Configuration} (hy : Admissible Y) {a b : Label}
    (hd : 0 < dt Y a b) (i u v : Label) (k : ℕ) :
    let x := phases Y hy a b i u
    let y := phases Y hy a b i v
    Zonal.Q k ⟪Y i,Y u⟫ ⟪Y i,Y v⟫ ⟪Y u,Y v⟫ =
      (x^k).re*(y^k).re + (x^k).im*(y^k).im :=
  let x := phases Y hy a b i u
  let y := phases Y hy a b i v
  let hn : (conj x * y).normSq = (1-⟪Y i,Y u⟫^2)*(1-⟪Y i,Y v⟫^2) := by
    rw [map_mul, Complex.normSq_conj, phase_norm hy hd, phase_norm hy hd]
  by rw [Zonal.Q_eq_re _ (phase_re hy hd i u v) hn, mul_pow, ← map_pow,
    Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add]

def det (u v w : ℝ) := 1+2*u*v*w-u^2-v^2-w^2

theorem det_component {Y : Configuration} (hy : Admissible Y) {a b : Label}
    (hd : 0 < dt Y a b) (k : Label) :
    det ⟪Y a,Y k⟫ ⟪Y b,Y k⟫ ⟪Y a,Y b⟫ =
      (dt Y a b * ⟪orient Y a b, Y k⟫)^2 :=
  have h := (product_normal hd (Y k) (Y k)).trans
    (mixed_cross (Y a) (Y b) (Y k) (Y k))
  by
    simp only [real_inner_self_eq_norm_sq,hy.2,one_pow,one_mul,mul_one] at h
    unfold det
    linear_combination -h

def sign (x : ℝ) : ℝ := if x < 0 then -1 else 1

theorem signed_sqrt (x : ℝ) : sign x * Real.sqrt (x^2) = x :=
  if h : x < 0 then by simp [sign,h,Real.sqrt_sq_eq_abs,abs_of_neg h]
  else by simp [sign,h,Real.sqrt_sq (le_of_not_gt h)]

theorem normal_value {Y : Configuration} (hy : Admissible Y) {a b : Label}
    (hd : 0 < dt Y a b) (k : Label) :
    ⟪orient Y a b, Y k⟫ =
    sign ⟪orient Y a b, Y k⟫ * Real.sqrt (det ⟪Y a,Y k⟫ ⟪Y b,Y k⟫ ⟪Y a,Y b⟫) /
      dt Y a b :=
  let x := ⟪orient Y a b, Y k⟫
  let hs : sign (dt Y a b * x) = sign x := by
    simp only [sign, show dt Y a b * x < 0 ↔ x < 0 from by
      simpa only [mul_zero] using (mul_lt_mul_iff_right₀ hd : dt Y a b*x < dt Y a b*0 ↔ x < 0)]
  by rw [det_component hy hd, ← hs, signed_sqrt, mul_div_cancel_left₀ _ hd.ne']
end
end Thomson18.Marked

