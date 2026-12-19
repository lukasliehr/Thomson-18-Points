import T18.GraphBoundsRadial

/-! Transfer the trivariate polynomial inequalities to the Coulomb terms.
The error allowance for each directed multiplier is the maximum magnitude
of its Chebyshev polynomial times the reciprocal-cube error. -/
noncomputable section
namespace Thomson18.Crossing.Price
open scoped RealInnerProductSpace
open CAP.Wsos CAP.ThreePoint Finset

open Labelled

private theorem tangent_le {Y : Configuration} (ha : Admissible Y) (i j k : Label) :
    |tangentProduct Y i j k| ≤ 1 :=
  have hu : |⟪Y i,Y j⟫| ≤ 1 := by simpa only [ha.2,one_mul] using abs_real_inner_le_norm (Y i) (Y j)
  have hv : |⟪Y i,Y k⟫| ≤ 1 := by simpa only [ha.2,one_mul] using abs_real_inner_le_norm (Y i) (Y k)
  have hp : ⟪Y i,Y j⟫^2 ≤ 1 := by simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) hu 2
  have hq : ⟪Y i,Y k⟫^2 ≤ 1 := by simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) hv 2
  have hprod := mul_le_one₀ (sub_le_self (1:ℝ) (sq_nonneg ⟪Y i,Y j⟫))
    (sub_nonneg.mpr hq) (sub_le_self (1:ℝ) (sq_nonneg ⟪Y i,Y k⟫))
  have hdet := gram_nonneg (ha.2 i) (ha.2 j) (ha.2 k)
  have hh : |tangentProduct Y i j k|^2 ≤ 1^2 := by
    rw [sq_abs,tangentProduct]
    linarith only [hprod,hdet]
  le_of_sq_le_sq hh zero_le_one

private theorem price_loss {F t C x d e : ℝ}
    (hF : |F| ≤ C) (ht : |t| ≤ 1) (he : |x-d| ≤ e) :
    t*F*x - C*e ≤ F * (d*t) :=
  have h1 : |t*F| ≤ C :=
    (abs_mul t F).le.trans ((mul_le_of_le_one_left (abs_nonneg F) ht).trans hF)
  have h2 : t*F*(x-d) ≤ C*e := (le_abs_self _).trans <|
    (abs_mul _ _).le.trans (mul_le_mul h1 he (abs_nonneg _) ((abs_nonneg _).trans h1))
  by linarith only [h2]

def approximate (i j k : Label) (u v w : ℝ) :=
  (w-u*v) * weight i j u * cube (kind i k) v -
  mag (forces (kind i j) (marked i)) * err (kind i k)

def upper (i j k : Label) (u v w : ℝ) :=
  kernel i j k u v w - (approximate i j k u v w + approximate i k j v u w)/2

def test (i j k : Label) (u v w : ℝ) :=
  offered i j k u + offered i k j v + offered j k i w -
    2 * (upper i j k u v w + upper j i k u w v + upper k i j v w u)

/-- The five C04 types, before grouping equal polynomials by symmetry. -/
def FiveTests : Prop :=
  ∀ i j k, Distinct3 i j k →
    ∀ u ∈ interval (kind i j), ∀ v ∈ interval (kind i k), ∀ w ∈ interval (kind j k),
    0 ≤ 1 + 2*u*v*w - u^2 - v^2 - w^2 →
    tripleCost i j k ≤ test i j k u v w

variable {Y : Configuration} {i j k : Label}

theorem approximate_le (hs : Panel Y) (hij : i ≠ j) (hik : i ≠ k) :
    approximate i j k ⟪Y i,Y j⟫ ⟪Y i,Y k⟫ ⟪Y j,Y k⟫ ≤ directed Y (action Y) i j k :=
  have hw : |weight i j ⟪Y i,Y j⟫| ≤ mag (forces (kind i j) (marked i)) :=
    poly_abs _ (inside (hs.boxes i j hij))
  by rw [directed,if_pos hij]; exact price_loss hw (tangent_le hs.adm i j k) (hs.derivative i k hik)

theorem net_le (hs : Panel Y) (hij : i ≠ j) (hik : i ≠ k) :
    net Y i j k ≤ upper i j k ⟪Y i,Y j⟫ ⟪Y i,Y k⟫ ⟪Y j,Y k⟫ :=
  have ha := approximate_le hs hij hik
  have hb := approximate_le hs hik hij
  have hb' : approximate i k j ⟪Y i,Y k⟫ ⟪Y i,Y j⟫ ⟪Y j,Y k⟫ ≤ directed Y (action Y) i k j :=
    by rw [real_inner_comm (Y k) (Y j)]; exact hb
  sub_le_sub le_rfl (div_le_div_of_nonneg_right (add_le_add ha hb') (by norm_num))

theorem triple_bound (hs : Panel Y) (hf : FiveTests) (i j k : Label) (hd : Distinct3 i j k) :
    tripleCost i j k ≤ Labelled.tri (net Y) (sharesY Y) i j k :=
  have h₁ := net_le hs hd.1 hd.2.1
  have h₂ : net Y j i k ≤ upper j i k ⟪Y i,Y j⟫ ⟪Y j,Y k⟫ ⟪Y i,Y k⟫ :=
    by rw [real_inner_comm (Y j) (Y i)]; exact net_le hs hd.1.symm hd.2.2
  have h₃ : net Y k i j ≤ upper k i j ⟪Y i,Y k⟫ ⟪Y j,Y k⟫ ⟪Y i,Y j⟫ :=
    by rw [real_inner_comm (Y k) (Y i),real_inner_comm (Y k) (Y j)]
       exact net_le hs hd.2.1.symm hd.2.2.symm
  have htot := add_le_add (add_le_add h₁ h₂) h₃
  have ht := hf i j k hd _ (hs.boxes i j hd.1) _ (hs.boxes i k hd.2.1) _
    (hs.boxes j k hd.2.2) (gram_nonneg (hs.adm.2 i) (hs.adm.2 j) (hs.adm.2 k))
  ht.trans (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left htot (by norm_num)))

theorem at_four_bound (hr : RadialTests) (hf : FiveTests) : TestFour :=
  fun Y hy hc hg ht =>
    have hp := panel hy.1 hc hg hr
    have h := Labelled.compare (loss := fun _ _ => 0) (net_nonneg hy.1 hy.2.1)
      (zonal_nonneg hy.1) (triple_bound hp hf) (pair_control hp)
    have h₀ : dsum3 tripleCost/6 - Labelled.trace (zonal Y) ≤ energy Y + off (adjustment Y)/2 :=
      by simpa only [Labelled.lower,net_zero,sum_const_zero,off_zero,zero_div,sub_zero] using h
    (enough hy.1).trans_le (h₀.trans (add_le_of_nonpos_right
      (div_nonpos_of_nonpos_of_nonneg (charged hg ht) (by norm_num))))

theorem mixed_of_price (hr : RadialTests) (hf : FiveTests) (hy : Queue.Competitive Y)
    (hc : Cap Y) : MixedTest Y :=
  to_mixed (at_four_bound hr hf) hy hc

#print axioms mixed_of_price

end Thomson18.Crossing.Price

