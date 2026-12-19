import T18.AnchorsPoly
/-! # Cubic Taylor minorant with its remainder factored -/
noncomputable section
namespace Thomson18.Anchors
open Finset
open scoped RealInnerProductSpace

def cubic (z : ℝ) := 1 + z/2 + 3*z^2/8 + 5*z^3/16
def taylor (d a t : ℝ) := a * cubic ((t-d)/(1-d))

theorem cubic_le_one {z : ℝ} (hz : 0 ≤ z) : cubic z ^ 2 * (1-z) ≤ 1 :=
  have eq : 1 - cubic z ^ 2 * (1-z) = z^4*(140+56*z+35*z^2+25*z^3)/256 := by
    unfold cubic
    ring
  sub_nonneg.mp (eq.symm ▸ (by positivity : 0 ≤ z^4*(140+56*z+35*z^2+25*z^3)/256))

theorem taylor_le {d a t r : ℝ} (hd : d ≤ t) (ht : t < 1)
    (ha : a^2*(2-2*d) ≤ 1) (hr : 0 < r) (he : r^2 = 2-2*t) :
    taylor d a t ≤ r⁻¹ :=
  let z := (t-d)/(1-d)
  have hd' : 0 < 1-d := sub_pos.mpr (hd.trans_lt ht)
  have hz : 0 ≤ z := div_nonneg (sub_nonneg.mpr hd) hd'.le
  have hs : (taylor d a t * r)^2 =
      a^2*(2-2*d) * (cubic z ^ 2 * (1-z)) :=
    calc
      _ = a^2*(cubic z)^2*(2-2*t) := by rw [mul_pow, taylor, mul_pow, he]
      _ = _ := by
        have hm : (1-d)*z = t-d := mul_div_cancel₀ _ hd'.ne'
        linear_combination 2*a^2*(cubic z)^2 * hm
  have he' : (taylor d a t * r)^2 ≤ 1 :=
    hs.trans_le <| (mul_le_of_le_one_right (mul_nonneg (sq_nonneg a) (by linarith))
      (cubic_le_one hz)).trans ha
  (mul_le_mul_iff_left₀ hr).mp (by rw [inv_mul_cancel₀ hr.ne']; nlinarith only [he', sq_nonneg (taylor d a t * r-1)])

def Record.raw (R : Record) (d a r s t : ℝ) :=
  let u := 1-r^2/2
  let v := 1-s^2/2
  let p := (1+t)/2
  let q := (1-t)/2
  r^3*s^3*((1 + R.c*(1+t))*taylor d a t + R.polyCost p q - 120.08446745 +
    16*R.polyLin ((u+v)/2) ((u-v)/2) p q) +
    16*(r^2*s^3 + s^2*r^3 + R.c*((v-t*u)*s^3 + (u-t*v)*r^3))

def blend (D E : Record) (d e a r s t : ℝ) :=
  (e-t)*D.raw d a r s t + (t-d)*E.raw d a r s t

theorem raw_aux {r s u v t c C L f g : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hfg : (1+c*(1+t))*f ≤ (1+c*(1+t))*g) :
    r^3*s^3*((1 + c*(1+t))*f + C - 120.08446745 + 16*L) +
      16*(r^2*s^3 + s^2*r^3 + c*((v-t*u)*s^3 + (u-t*v)*r^3)) ≤
    r^3*s^3*((1+c*(1+t))*g + C - 120.08446745 +
      16*(r⁻¹ + s⁻¹ + L + c*((r⁻¹)^3*(v-t*u) + (s⁻¹)^3*(u-t*v)))) :=
  have h₁ := mul_le_mul_of_nonneg_left hfg (show 0 ≤ r^3*s^3 by positivity)
  by
    field_simp
    linarith only [h₁]

theorem raw_bound (R : Record) {X : Configuration} {i j k : Label}
    (hy : Admissible X) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {d a : ℝ} (hd : -1 < d) (hl : d ≤ ⟪X i,X j⟫) (hu : ⟪X i,X j⟫ < 1)
    (ha : a^2 * (2-2*d) ≤ 1) :
    R.raw d a ‖X i-X k‖ ‖X j-X k‖ ⟪X i,X j⟫ ≤
      ‖X i-X k‖^3 * ‖X j-X k‖^3 * R.score X i j k :=
  have hlo := hd.trans_le hl
  have he : ‖X i-X j‖^2 = 2-2*⟪X i,X j⟫ := by linarith only [chord hy i j]
  have hf := taylor_le hl hu ha (chord_pos hy hij) he
  have hc : 0 ≤ 1 + R.c*(1+⟪X i,X j⟫) := by
    linarith only [mul_le_mul_of_nonneg_right R.opening (show 0 ≤ 1+⟪X i,X j⟫ by linarith),hu]
  have hn := lifted_linear R hlo hu _ (frame_unit hy hlo hu k)
  have hn' : R.polyLin ((⟪X i,X k⟫+⟪X j,X k⟫)/2) ((⟪X i,X k⟫-⟪X j,X k⟫)/2)
        ((1+⟪X i,X j⟫)/2) ((1-⟪X i,X j⟫)/2) =
        totalLin R.d (R.scaled ⟪X i,X j⟫) (frame X i j k) := by
    simpa only [coord_avg hlo, coord_diff hu] using hn
  by
    simp only [Record.raw, Record.score, test, openTerm, openingRow, tangentProduct, price,
      real_inner_comm (X i) (X j), ← chord hy, lifted_cost R hlo hu, hn']
    exact raw_aux (chord_pos hy hik) (chord_pos hy hjk) (mul_le_mul_of_nonneg_left hf hc)

end Thomson18.Anchors

