import T18.GraphBoundsCrossingVectors
import T18.GraphBoundsCrossingArithmetic

/-! Adapted from Thomson17-Verify/T17/CrossingBounds.lean using the 18-point mixed-arc thresholds.

 From two intersecting short arcs to the marked inequalities used for C04. -/
open scoped RealInnerProductSpace
noncomputable section
namespace Thomson18.Crossing

/-- Variables u and v describe the diagonals. The four remaining entries are
the products from the two ends of the first diagonal to the two ends of the other. -/
structure Constraints (u v p q r s : ℝ) : Prop where
  diagonal₁ : u ∈ Set.Icc (0.35:ℝ) 0.641
  diagonal₂ : v ∈ Set.Icc (0.35:ℝ) 0.641
  side₁ : p ∈ Set.Icc (0.390:ℝ) 0.744
  side₂ : q ∈ Set.Icc (0.390:ℝ) 0.744
  side₃ : r ∈ Set.Icc (0.390:ℝ) 0.744
  side₄ : s ∈ Set.Icc (0.390:ℝ) 0.744
  crossing : 0.852*(u+v-2*0.35) ≤ penalty p + penalty q + penalty r + penalty s

theorem scalar_bounds {u v a b L R p q r s : ℝ}
    (hu : u ∈ Set.Icc (0.35:ℝ) 1) (hv : v ∈ Set.Icc (0.35:ℝ) 1)
    (hL : L^2 = wlen ((1+u)/2) a) (hR : R^2 = wlen ((1+v)/2) b)
    (hL0 : 0 ≤ L) (hR0 : 0 ≤ R) (hT : L*R ≤ 0.744)
    (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (hma : R * heavy ((1+u)/2) |a| ≤ 0.744 * L)
    (hmb : L * heavy ((1+v)/2) |b| ≤ 0.744 * R)
    (hp : p ≤ 0.744) (hq : q ≤ 0.744) (hr : r ≤ 0.744) (hs : s ≤ 0.744)
    (hw : 4 * (L*R) = weighted a b p q r s) : Constraints u v p q r s := by
  have hax := weight_small hu ha hL (base_bound hv hR) hma hR0
  exact
    have hbx := weight_small hv hb hR (base_bound hu hL) hmb hL0
    have hsq : (L*R)^2 ≤ 0.744^2 :=
      pow_le_pow_left₀ (mul_nonneg hL0 hR0) hT 2
    have hlow := tangent hu hv hL hR
      (by simpa using pow_le_pow_left₀ (abs_nonneg a) hax.le 2)
      (by simpa using pow_le_pow_left₀ (abs_nonneg b) hbx.le 2)
      ⟨mul_nonneg hL0 hR0,hT⟩
    have hminor : 4*(0.675 + 0.1577*(a^2+b^2)) ≤ weighted a b p q r s := by
      linarith only [hlow, hw, hu.1, hv.1, mul_nonneg (sq_nonneg a) (sq_nonneg b)]
    have hh := all_sides (by linarith : |a| < 1) (by linarith : |b| < 1) hp hq hr hs hminor
    ⟨⟨hu.1, diagonal_hi hu.2 hL (base_bound hv hR) hsq⟩,
     ⟨hv.1, diagonal_hi hv.2 hR (base_bound hu hL) (by rwa [mul_comm])⟩,
     ⟨hh.1,hp⟩, ⟨hh.2.1,hq⟩, ⟨hh.2.2.1,hr⟩, ⟨hh.2.2.2,hs⟩,
     by linarith only [hlow,hw,penalty_bound a b p q r s]⟩

theorem geometry {x y z w : Point} {a b : ℝ} (hc : crossAt x y z w a b)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (hxy : ⟪x,y⟫ ∈ Set.Icc (0.35:ℝ) 1) (hzw : ⟪z,w⟫ ∈ Set.Icc (0.35:ℝ) 1)
    (hxz : ⟪x,z⟫ ≤ 0.744) (hxw : ⟪x,w⟫ ≤ 0.744)
    (hyz : ⟪y,z⟫ ≤ 0.744) (hyw : ⟪y,w⟫ ≤ 0.744) :
    Constraints ⟪x,y⟫ ⟪z,w⟫ ⟪x,z⟫ ⟪x,w⟫ ⟪y,z⟫ ⟪y,w⟫ := by
  have hp : 0 < ‖blend z w b‖ := by
    nlinarith [base_bound hzw (a := b) (L := ‖blend z w b‖) (blend_len hz hw b),
      norm_nonneg (blend z w b)]
  exact scalar_bounds hxy hzw (blend_len hx hy a) (blend_len hz hw b)
    (norm_nonneg _) (norm_nonneg _)
    ((cross_product hc hp).symm.trans_le (blends_cap ha hb hxz hxw hyz hyw)) ha hb
    (heavy_cap hc hx hy hb hxz hxw hyz hyw)
    (heavy_cap (x := z) (y := w) (z := x) (w := y) (a := b) (b := a)
      (Eq.symm hc) hz hw ha
      ((real_inner_comm _ _).trans_le hxz) ((real_inner_comm _ _).trans_le hyz)
      ((real_inner_comm _ _).trans_le hxw) ((real_inner_comm _ _).trans_le hyw))
    hxz hxw hyz hyw
    ((congrArg (4 * ·) (cross_product hc hp).symm).trans (blend_dot x y z w a b))

end Thomson18.Crossing
