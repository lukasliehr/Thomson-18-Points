import T18.GapDefs

/-! The scalar lower support of the reciprocal chord length (§10.2).
All divisions here are by strictly positive quantities. -/
noncomputable section
namespace Thomson18.Gap
open scoped RealInnerProductSpace
open Finset

private theorem chord_divided {u v t : ℝ} (hu : 0 < u) (hv : 0 < v)
    (ht : v^2 = u^2 - 2*t) :
    v⁻¹ - u⁻¹ = t / u^3 + c u v * t^2 :=
  let e : t = (u^2-v^2)/2 := by linarith
  calc
    _ = ((u^2-v^2)/2)/u^3 + 2*(2*u+v)/(u^3*v*(u+v)^2) * ((u^2-v^2)/2)^2 := by
      (field_simp; ring)
    _ = _ := by rw [e, c]

private theorem c_factor {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    c u v = 2 * (2*u/v + 1) / (u^3 * (u+v)^2) :=
  show 2*(2*u+v)/(u^3*v*(u+v)^2) = _ from by field_simp

private theorem c_decreases {u v w : ℝ} (hu : 0 < u) (hv : 0 < v) (hvw : v ≤ w) :
    c u w ≤ c u v :=
  let hw := hv.trans_le hvw
  calc
    _ = 2 * (2*u/w + 1) / (u^3 * (u+w)^2) := c_factor hu hw
    _ ≤ 2 * (2*u/v + 1) / (u^3 * (u+v)^2) := by gcongr
    _ = _ := (c_factor hu hv).symm

private theorem complete_sq {C : ℝ} (hC : 0 < C) (L q : ℝ) :
    240*C/(240+C) * L^2 - 240*q^2 ≤ C*(L+q)^2 :=
  let e : C*(L+q)^2 - (240*C/(240+C) * L^2 - 240*q^2) =
      ((240+C)*q + C*L)^2/(240+C) := by (field_simp; ring)
  sub_nonneg.mp (e.symm ▸ (div_nonneg (sq_nonneg _) (by positivity)))

theorem scalar_support {s u v L q : ℝ} (hu : 0 < u) (hv : 0 < v)
    (ht : v^2 = u^2 - 2*(L+q)) (hV : v ≤ V s u) :
    (L+q)/u^3 + b s u * L^2 - 240*q^2 ≤ v⁻¹ - u⁻¹ :=
  let w := V s u
  let hw : 0 < w := hv.trans_le hV
  let hc : 0 < c u w := show 0 < 2*(2*u+w)/(u^3*w*(u+w)^2) from by positivity
  calc
    _ = (L+q)/u^3 + (b s u * L^2 - 240*q^2) := add_sub_assoc _ _ _
    _ ≤ (L+q)/u^3 + c u w * (L+q)^2 := add_le_add le_rfl (complete_sq hc L q)
    _ ≤ (L+q)/u^3 + c u v * (L+q)^2 :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right (c_decreases hu hv hV) (sq_nonneg _))
    _ = _ := (chord_divided hu hv ht).symm

end Thomson18.Gap

