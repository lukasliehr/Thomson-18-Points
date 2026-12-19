import T18.HeightDefs

/-! Existence and uniqueness on the two-height rectangle from a global
quadratic lower support. This avoids a differentiability requirement
at the boundary of the rectangle. -/

noncomputable section
namespace Thomson18.Height

theorem compact_J : IsCompact {p | J p} :=
  (isCompact_Icc (a := (675/1000:ℝ)) (b := 676/1000)).prod
    (isCompact_Icc (a := (203/1000:ℝ)) (b := 204/1000))

theorem midpoint_mem_J {p q : ℝ × ℝ} (hp : J p) (hq : J q) :
    J ((p.1 + q.1)/2, (p.2 + q.2)/2) :=
  ⟨⟨by linarith [hp.1.1,hq.1.1], by linarith [hp.1.2,hq.1.2]⟩,
   ⟨by linarith [hp.2.1,hq.2.1], by linarith [hp.2.2,hq.2.2]⟩⟩

private theorem within_square {a b u v : ℝ}
    (h : |a| + |b| < R) (g : a*u + b*v + (u^2 + v^2) ≤ 0) :
    |u| ≤ R ∧ |v| ≤ R :=
  let d := max |u| |v|
  have hu : |u| ≤ d := le_max_left _ _
  have hv : |v| ≤ d := le_max_right _ _
  have h₁ : -(a*u) ≤ |a| * d :=
    (neg_le_abs _).trans ((abs_mul a u).le.trans (mul_le_mul_of_nonneg_left hu (abs_nonneg _)))
  have h₂ : -(b*v) ≤ |b| * d :=
    (neg_le_abs _).trans ((abs_mul b v).le.trans (mul_le_mul_of_nonneg_left hv (abs_nonneg _)))
  have hd : d^2 ≤ u^2 + v^2 :=
    (le_total |u| |v|).elim
      (fun huv => by simpa [d, max_eq_right huv, sq_abs] using le_add_of_nonneg_left (a := v^2) (sq_nonneg u))
      (fun hvu => by simpa [d, max_eq_left hvu, sq_abs] using le_add_of_nonneg_right (a := u^2) (sq_nonneg v))
  have hle : d ≤ R := le_of_not_gt fun hlt =>
    have hs := mul_lt_mul_of_pos_right (h.trans hlt) (R_pos.trans hlt)
    by nlinarith only [hs, h₁, h₂, hd, g]
  ⟨hu.trans hle, hv.trans hle⟩

private theorem strict_of_midpoint {a b x y u v P Q M : ℝ}
    (hp : a*(x - (x+u)/2) + b*(y - (y+v)/2) +
      ((x - (x+u)/2)^2 + (y - (y+v)/2)^2) ≤ P - M)
    (hq : a*(u - (x+u)/2) + b*(v - (y+v)/2) +
      ((u - (x+u)/2)^2 + (v - (y+v)/2)^2) ≤ Q - M)
    (h : P ≤ M) (hne : ¬(x = u ∧ y = v)) : P < Q :=
  (not_and_or.mp hne).elim
    (fun hx => by nlinarith only [hp,hq,h,sq_pos_of_ne_zero (sub_ne_zero.mpr hx),sq_nonneg (y-v)])
    (fun hy => by nlinarith only [hp,hq,h,sq_pos_of_ne_zero (sub_ne_zero.mpr hy),sq_nonneg (x-u)])

def LowerSupports : Prop :=
  ∀ p, J p → ∃ a b : ℝ, (p = m → |a| + |b| < R) ∧
    ∀ q, J q → a * (q.1-p.1) + b * (q.2-p.2) +
      ((q.1-p.1)^2 + (q.2-p.2)^2) ≤ f q - f p

theorem exists_restricted_of (hc : ContinuousOn f {p | J p}) (hs : LowerSupports) :
    ∃ p, K p ∧ ∀ q, J q → p ≠ q → f p < f q :=
  let ⟨p, hp, hm⟩ := compact_J.exists_isMinOn ⟨m,m_mem_J⟩ hc
  have hmin := isMinOn_iff.mp hm
  let ⟨_, _, ha, hq⟩ := hs m m_mem_J
  ⟨p, within_square (ha rfl) ((hq p hp).trans (sub_nonpos.mpr (hmin m m_mem_J))),
    fun q hJ hn =>
      have hmid := midpoint_mem_J hp hJ
      let ⟨_, _, _, ht⟩ := hs _ hmid
      strict_of_midpoint (ht p hp) (ht q hJ) (hmin _ hmid)
        (fun eq => hn (Prod.ext eq.1 eq.2))⟩

end Thomson18.Height
