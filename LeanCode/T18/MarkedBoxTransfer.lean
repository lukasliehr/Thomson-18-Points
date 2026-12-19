import T18.MarkedBoxFinished
import T18.MarkedCellCoverage

/-! Transfer a completed product-domain proof to the original chord parameters.
Exclude the proved −0.08 endpoint from the remaining ordinary hypotheses. -/
namespace Thomson18.Marked.Cell
noncomputable section

private theorem prod_lower {x : ℝ} (hx : |x| ≤ 1) : -1 ≤ Plain.prod x := by
  have he : Plain.radius x ≤ 2 := by
    unfold Plain.radius
    linarith only [(abs_le.mp hx).2]
  have h := pow_le_pow_left₀ (Plain.radius_pos hx).le he 2
  unfold Plain.prod
  linarith only [h]

private theorem prod_reverse {x y : ℝ} (hx : |x| ≤ 1) (hxy : x ≤ y) :
    Plain.prod y ≤ Plain.prod x := by
  have he : Plain.radius x ≤ Plain.radius y := by
    unfold Plain.radius
    linarith only [hxy]
  have h := pow_le_pow_left₀ (Plain.radius_pos hx).le he 2
  unfold Plain.prod
  linarith only [h]

theorem ordinary_of_product {r : Fin 19} (h : Box12.Cover.EndpointTest r)
    {x y z : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1)
    (hxy : x ≤ y) (hyz : y ≤ z) (hu : Plain.prod x ≤ 744/1000)
    (hd : 0 ≤ det (Plain.prod x) (Plain.prod y) (Plain.prod z)) :
    0 ≤ 2^52 * Poly.ordinary r (Plain.radius x) (Plain.radius y) (Plain.radius z) := by
  have hvu := prod_reverse hx hxy
  have hwv := prod_reverse hy hyz
  have hv := hvu.trans hu
  have hw := hwv.trans hv
  have hp := h _ _ _ ⟨prod_lower hx,hu⟩ ⟨prod_lower hy,hv⟩ ⟨prod_lower hz,hw⟩ hd hvu hwv
  rw [← Poly.power_eq r hx hy hz,Plain.cleared]
  exact mul_nonneg (mul_nonneg (by positivity) (pow_nonneg
    (mul_nonneg (mul_nonneg (Plain.radius_pos hx).le (Plain.radius_pos hy).le)
      (Plain.radius_pos hz).le) _)) hp

def OrdinaryExcept4 : Prop :=
  ∀ r : Fin 19, r ≠ 4 → ∀ x y z : ℝ, |x| ≤ 1 → |y| ≤ 1 → |z| ≤ 1 → x ≤ y → y ≤ z →
    Plain.prod x ≤ 744/1000 → 0 ≤ det (Plain.prod x) (Plain.prod y) (Plain.prod z) →
    ¬ Covers (plainCells r.val) (Plain.radius x) (Plain.radius y) (Plain.radius z) →
    0 ≤ 2^52 * Poly.ordinary r (Plain.radius x) (Plain.radius y) (Plain.radius z)

theorem ordinaryRemaining_of_except4 (h : OrdinaryExcept4) : OrdinaryRemaining := by
  intro r x y z hx hy hz hxy hyz hu hd hk
  by_cases hr : r = 4
  · subst r
    exact ordinary_of_product Box12.E4.signed hx hy hz hxy hyz hu hd
  · exact h r hr x y z hx hy hz hxy hyz hu hd hk

#print axioms ordinaryRemaining_of_except4
end
end Thomson18.Marked.Cell
