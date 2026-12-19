import T18.Basic

/-! A06. Exact real-variable bounds for the signed angles at the two poles
of a common-neighbour lens. The two radii use different secants. -/

noncomputable section
namespace Thomson18.Drawing.Lens
open Real

def β := arccos (37 / 137)
def rad (p : ℝ) := √(1-p^2)
def NearSide (p : ℝ) := p ∈ Set.Icc (0.37 : ℝ) 0.744

theorem β_nonneg : 0 ≤ β := arccos_nonneg _
theorem β_lt : β < π/2 := arccos_lt_pi_div_two.mpr (by norm_num)
theorem cos_β : cos β = 37/137 := cos_arccos (by norm_num) (by norm_num)

theorem cos_half_gt : 0.78 < cos (β/2) :=
  have h := pi_pos
  have h' := β_lt
  by
    rw [cos_half (by linarith [β_nonneg]) (by linarith), cos_β]
    exact lt_sqrt_of_sq_lt (by norm_num)

theorem NearSide.sq {p} (hp : NearSide p) : 0 < 1 - p^2 := by
  nlinarith [hp.1,hp.2]

theorem NearSide.pos {p} (hp : NearSide p) : 0 < rad p := Real.sqrt_pos.mpr hp.sq

theorem NearSide.direction {p q t : ℝ} (hp : NearSide p) (hq : NearSide q)
    (ht : t < 0.37) : 0 < q - t * p := by
  linarith only [hq.1, hp.2, mul_lt_mul_of_pos_right ht (show 0 < p by linarith [hp.1])]

theorem NearSide.first_secant {p} (hp : NearSide p) : 1.18 - 0.70*p ≤ rad p :=
  le_sqrt_of_sq_le (by linarith only [hp.1, hp.2, mul_nonneg (sub_nonneg.mpr hp.1) (sub_nonneg.mpr hp.2)])

theorem NearSide.second_secant {p} (hp : NearSide p) : √(137/63) * (1-p) ≤ rad p :=
  le_sqrt_of_sq_le (by
    rw [mul_pow,Real.sq_sqrt (by norm_num)]
    linarith only [mul_nonneg (sub_nonneg.mpr hp.1) (show 0 ≤ 1-p by linarith [hp.2])])

theorem near_gap {p q : ℝ} (hp : NearSide p) (hq : NearSide q) :
    0.744 - p*q < 0.78 * (rad p * rad q) :=
  have hs := mul_le_mul hp.first_secant hq.first_secant (by linarith [hq.2]) hp.pos.le
  by linarith only [hs, mul_nonneg (sub_nonneg.mpr hp.1) (sub_nonneg.mpr hq.1),
    mul_nonneg (sub_nonneg.mpr hp.2) (sub_nonneg.mpr hq.2),
    mul_nonneg (sub_nonneg.mpr hp.1) (sub_nonneg.mpr hq.2),
    mul_nonneg (sub_nonneg.mpr hp.2) (sub_nonneg.mpr hq.1)]

theorem far_gap {p q : ℝ} (hp : NearSide p) (hq : NearSide q) :
    0.37 - p*q ≤ 37/137 * (rad p * rad q) :=
  have hs := mul_le_mul hp.second_secant hq.second_secant
    (mul_nonneg (sqrt_nonneg _) (by linarith [hq.2])) hp.pos.le
  by
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (by norm_num)] at hs
    linarith only [hs,mul_nonneg (sub_nonneg.mpr hp.1) (sub_nonneg.mpr hq.1)]

theorem NearSide.upper {p} (hp : NearSide p) : rad p ≤ rad 0.37 :=
  Real.sqrt_le_sqrt (by nlinarith [hp.1])

theorem pole_bound {t : ℝ} (ht : t < 0.37) (hs : 0 < 1-t^2) :
    rad t * rad 0.37 ≤ 1.37 * (1-t) :=
  le_of_sq_le_sq (by
    unfold rad
    rw [mul_pow, sq_sqrt hs.le, sq_sqrt (by norm_num)]
    linarith only [mul_nonneg (sub_nonneg.mpr ht.le) (show 0 ≤ 1-t by linarith)]) (by linarith)


theorem mean_bound {t p q : ℝ} (hp : NearSide p) (hq : NearSide q)
    (ht : t < 0.37) (hs : 0 < 1-t^2) :
    2 * (37/137) ≤ (q-t*p)/(rad t * rad p) + (p-t*q)/(rad t * rad q) :=
  have hrt : 0 < rad t := sqrt_pos.mpr hs
  have hu := mul_le_mul_of_nonneg_left hp.upper hrt.le
  have hv := mul_le_mul_of_nonneg_left hq.upper hrt.le
  have ha := div_le_div_of_nonneg_left (hp.direction hq ht).le (mul_pos hrt hp.pos) hu
  have hb := div_le_div_of_nonneg_left (hq.direction hp ht).le (mul_pos hrt hq.pos) hv
  have hr : 0 < rad 0.37 := NearSide.pos (by norm_num [NearSide,Set.mem_Icc])
  le_trans (by
    rw [← add_div, le_div_iff₀ (mul_pos hrt hr)]
    linarith only [pole_bound ht hs, mul_nonneg (show 0 ≤ p+q-2*0.37 by linarith [hp.1,hq.1])
      (show 0 ≤ 1-t by linarith)]) (add_le_add ha hb)

def Acute (a : ℝ) := a ∈ Set.Ioo (-(π/2)) (π/2)

theorem mean_le {a b : ℝ} (ha : Acute a) (hb : Acute b)
    (h : 2 * (37/137) ≤ cos a + cos b) : |(a+b)/2| ≤ β :=
  have h' : Acute ((a+b)/2) :=
    ⟨by linarith [ha.1,hb.1], by linarith [ha.2,hb.2]⟩
  have hh := mul_le_mul_of_nonneg_left (cos_le_one ((a-b)/2))
    (show 0 ≤ 2 * cos ((a+b)/2) from mul_nonneg (by norm_num) (cos_pos_of_mem_Ioo h').le)
  have ht : cos β ≤ cos |(a+b)/2| := by
    rw [cos_abs, cos_β]
    linarith only [h,hh,cos_add_cos a b]
  le_of_not_gt fun he => ht.not_gt (cos_lt_cos_of_nonneg_of_le_pi β_nonneg
    (abs_le.mpr ⟨by linarith [h'.1,pi_pos], by linarith [h'.2,pi_pos]⟩) he)

theorem lower_distance {a b h : ℝ} (hh : h ≤ π)
    (hcos : cos (a-b) < cos h) : h < |a-b| :=
  lt_of_not_ge fun he =>
    have h := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg (a-b)) hh he
    hcos.not_ge (by simpa only [cos_abs] using h)


/-- Arguments of the tangent vectors in a common orientation. -/
def signed (x y : ℝ) := if y < 0 then -arccos x else arccos x

theorem signed_acute {x : ℝ} (hx : 0 < x) (y : ℝ) : Acute (signed x y) :=
  have h := arccos_lt_pi_div_two.mpr hx
  have hp := arccos_nonneg x
  if hy : y < 0 then by
    simpa [Acute,signed,hy] using (show -arccos x ∈ Set.Ioo (-(π/2)) (π/2)
      from ⟨by linarith,by linarith⟩)
  else by
    simpa [Acute,signed,hy] using (show arccos x ∈ Set.Ioo (-(π/2)) (π/2)
      from ⟨by linarith,h⟩)

theorem signed_trig {x y : ℝ} (hx : 0 < x) (he : x^2 + y^2 = 1) :
    cos (signed x y) = x ∧ sin (signed x y) = y :=
  have hu : x ≤ 1 := by nlinarith [sq_nonneg y]
  have h₁ := cos_arccos (by linarith) hu
  have h₂ : sin (arccos x) = |y| := by
    rw [sin_arccos,show 1-x^2 = y^2 by linarith, sqrt_sq_eq_abs]
  if hy : y < 0 then by simp [signed,hy,h₁,h₂,abs_of_neg hy]
  else by simp [signed,hy,h₁,h₂,abs_of_nonneg (not_lt.mp hy)]

theorem sine_order {a b : ℝ} (ha : Acute a) (hb : Acute b) (h : a < b) :
    0 < sin b * cos a - cos b * sin a :=
  (sin_sub b a) ▸ sin_pos_of_pos_of_lt_pi (sub_pos.mpr h) (by linarith [ha.1,hb.2])

end Thomson18.Drawing.Lens
