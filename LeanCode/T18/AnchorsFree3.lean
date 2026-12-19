import T18.AnchorsLegendre
import CAP.UniPos.PolySound

noncomputable section
namespace Thomson18.Anchors
open Zonal
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
open CAP.UniPos Finset

def free3 (x : ℝ) := (2172591270079 / 2500000000000) + (3099312493879 / 5000000000000) * P 1 x + (25294326003 / 62500000000) * P 2 x + (591001281729 / 2500000000000) * P 3 x + (47315859983 / 400000000000) * P 4 x + (231330462907 / 5000000000000) * P 5 x + (5518989471 / 500000000000) * P 6 x + (8998418263 / 5000000000000) * P 9 x + (3992074231 / 2000000000000) * P 10 x + (2361295049 / 2500000000000) * P 11 x

namespace free3
def par : PParams := ⟨23, 66, 66, 301, 7, 0, 0⟩
def data : ℕ := 0x80005eaf9b50f925a00000000000000007ff70b481fb0369160000000000000000805ea675604fa035200000000000000007dc3e580e5615f32200000000000000008880eb46e146ef00200000000000000006ada3b9f3cb2a88020000000000000000a2c0aad6680f87002000000000000000059a7218ef85f9000200000000000000009fdd7c8223a810002000000000000000064ae181195978000200000000000000009987c569bde28000200000000000000006afcd0716cb400002246139ca80000000
def cut : List ℕ := [64, 96, 104, 108, 110, 111, 112, 128, 160, 176, 178, 180, 184, 192, 200, 204, 208, 224, 232, 236, 238, 240, 248, 252, 253, 254, 256]
theorem ok : checkPoly par data 0 cut = true := by decide +kernel
theorem eval (r : ℝ) :
    pEvalG par data r = 2621440000000000000 * (1 - r * (free3 (1-r^2/2) + 0)) :=
  have h0 : coefZG par data 0 = 2621440000000000000 := by decide +kernel
  have h1 : coefZG par data 1 = -6056424756518846464 := by decide +kernel
  have h2 : coefZG par data 2 = 0 := by decide +kernel
  have h3 : coefZG par data 3 = 7358624123008450560 := by decide +kernel
  have h4 : coefZG par data 4 = 0 := by decide +kernel
  have h5 : coefZG par data 5 = -7874438093244334080 := by decide +kernel
  have h6 : coefZG par data 6 = 0 := by decide +kernel
  have h7 : coefZG par data 7 = 9184513133658521600 := by decide +kernel
  have h8 : coefZG par data 8 = 0 := by decide +kernel
  have h9 : coefZG par data 9 = -11052811793729699840 := by decide +kernel
  have h10 : coefZG par data 10 = 0 := by decide +kernel
  have h11 : coefZG par data 11 = 10016756922654268416 := by decide +kernel
  have h12 : coefZG par data 12 = 0 := by decide +kernel
  have h13 : coefZG par data 13 = -6095359875229244928 := by decide +kernel
  have h14 : coefZG par data 14 = 0 := by decide +kernel
  have h15 : coefZG par data 15 = 2450992955928591360 := by decide +kernel
  have h16 : coefZG par data 16 = 0 := by decide +kernel
  have h17 : coefZG par data 17 = -644131279553069880 := by decide +kernel
  have h18 : coefZG par data 18 = 0 := by decide +kernel
  have h19 : coefZG par data 19 = 106566683472068820 := by decide +kernel
  have h20 : coefZG par data 20 = 0 := by decide +kernel
  have h21 : coefZG par data 21 = -10083481572812219 := by decide +kernel
  have h22 : coefZG par data 22 = 0 := by decide +kernel
  have h23 : coefZG par data 23 = 416433272251542 := by decide +kernel
  by
    unfold pEvalG
    rw [show par.n = 23 from rfl, sum_range_succ _ 23, sum_range_succ _ 22, sum_range_succ _ 21, sum_range_succ _ 20, sum_range_succ _ 19, sum_range_succ _ 18, sum_range_succ _ 17, sum_range_succ _ 16, sum_range_succ _ 15, sum_range_succ _ 14, sum_range_succ _ 13, sum_range_succ _ 12, sum_range_succ _ 11, sum_range_succ _ 10, sum_range_succ _ 9, sum_range_succ _ 8, sum_range_succ _ 7, sum_range_succ _ 6, sum_range_succ _ 5, sum_range_succ _ 4, sum_range_succ _ 3, sum_range_succ _ 2, sum_range_succ _ 1, sum_range_succ _ 0, sum_range_zero]
    simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, free3, leg1, leg2, leg3, leg4, leg5, leg6, leg9, leg10, leg11, Int.cast_neg, Int.cast_ofNat, Int.cast_zero]
    ring

theorem bound (r : ℝ) (hr : 0 < r) (hu : r ≤ 2) :
    free3 (1-r^2/2) + 0 ≤ r⁻¹ :=
  have lo : ((0:ℕ):ℝ) - par.off ≤ r * 2^par.s := by
    simpa [par] using (mul_pos hr (by positivity : (0:ℝ) < 2^7)).le
  have hi : r ≤ ((lastCut 0 cut : ℝ) - par.off) / 2 ^ par.s := by
    rw [show lastCut 0 cut = 256 from rfl]
    norm_num [par]
    linarith
  have he := (checkPoly_sound par data 0 cut ok r
    ((div_le_iff₀ (by positivity : (0:ℝ) < 2^par.s)).mpr lo) hi).1
  have hq := he.trans_eq (eval r)
  (mul_le_mul_iff_right₀ hr).mp (by rw [mul_inv_cancel₀ hr.ne']; linarith only [hq])
end free3

end Thomson18.Anchors
