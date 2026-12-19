import T18.AnchorsLegendre
import CAP.UniPos.PolySound

noncomputable section
namespace Thomson18.Anchors
open Zonal
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
open CAP.UniPos Finset

def free8 (x : ℝ) := (1086822738159 / 1250000000000) + (388165411983 / 625000000000) * P 1 x + (812880132907 / 2000000000000) * P 2 x + (2382235999841 / 10000000000000) * P 3 x + (29928108073 / 250000000000) * P 4 x + (235202721471 / 5000000000000) * P 5 x + (113186210313 / 10000000000000) * P 6 x + (17804809057 / 10000000000000) * P 9 x + (19939890697 / 10000000000000) * P 10 x + (9177759427 / 10000000000000) * P 11 x

namespace free8
def par : PParams := ⟨23, 67, 67, 325, 8, 0, 0⟩
def data : ℕ := 0x80005c014ff33f33300000000000000001ffdd19e6a74a109840000000000000000805c6e55a78e8722100000000000000001f7402646e13d74c840000000000000000885734ac009e9180100000000000000001acde31173533700040000000000000000a239a343829bab00100000000000000001686bd19f2662b000400000000000000009fbd176f8cf2e000100000000000000001920122abb49f00004000000000000000099bdb4b3cf160000100000000000000001abac67b02d100000448c2739500000000
def cut : List ℕ := [128, 192, 208, 216, 220, 221, 222, 224, 256, 320, 352, 356, 360, 368, 384, 400, 408, 416, 448, 464, 472, 476, 480, 496, 504, 508, 512]
theorem ok : checkPoly par data 0 cut = true := by decide +kernel
theorem eval (r : ℝ) :
    pEvalG par data r = 5242880000000000000 * (1 - r * (free8 (1-r^2/2) + 0)) :=
  have h0 : coefZG par data 0 = 5242880000000000000 := by decide +kernel
  have h1 : coefZG par data 1 = -12152735581723426816 := by decide +kernel
  have h2 : coefZG par data 2 = 0 := by decide +kernel
  have h3 : coefZG par data 3 = 14838698447303868416 := by decide +kernel
  have h4 : coefZG par data 4 = 0 := by decide +kernel
  have h5 : coefZG par data 5 = -15852031496660582400 := by decide +kernel
  have h6 : coefZG par data 6 = 0 := by decide +kernel
  have h7 : coefZG par data 7 = 18296079629180928000 := by decide +kernel
  have h8 : coefZG par data 8 = 0 := by decide +kernel
  have h9 : coefZG par data 9 = -21844811979565998080 := by decide +kernel
  have h10 : coefZG par data 10 = 0 := by decide +kernel
  have h11 : coefZG par data 11 = 19729454250491467776 := by decide +kernel
  have h12 : coefZG par data 12 = 0 := by decide +kernel
  have h13 : coefZG par data 13 = -11980592957219217408 := by decide +kernel
  have h14 : coefZG par data 14 = 0 := by decide +kernel
  have h15 : coefZG par data 15 = 4808055909013294080 := by decide +kernel
  have h16 : coefZG par data 16 = 0 := by decide +kernel
  have h17 : coefZG par data 17 = -1260923723926804080 := by decide +kernel
  have h18 : coefZG par data 18 = 0 := by decide +kernel
  have h19 : coefZG par data 19 = 208136096158333200 := by decide +kernel
  have h20 : coefZG par data 20 = 0 := by decide +kernel
  have h21 : coefZG par data 21 = -19646291490102992 := by decide +kernel
  have h22 : coefZG par data 22 = 0 := by decide +kernel
  have h23 : coefZG par data 23 = 809285648513433 := by decide +kernel
  by
    unfold pEvalG
    rw [show par.n = 23 from rfl, sum_range_succ _ 23, sum_range_succ _ 22, sum_range_succ _ 21, sum_range_succ _ 20, sum_range_succ _ 19, sum_range_succ _ 18, sum_range_succ _ 17, sum_range_succ _ 16, sum_range_succ _ 15, sum_range_succ _ 14, sum_range_succ _ 13, sum_range_succ _ 12, sum_range_succ _ 11, sum_range_succ _ 10, sum_range_succ _ 9, sum_range_succ _ 8, sum_range_succ _ 7, sum_range_succ _ 6, sum_range_succ _ 5, sum_range_succ _ 4, sum_range_succ _ 3, sum_range_succ _ 2, sum_range_succ _ 1, sum_range_succ _ 0, sum_range_zero]
    simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, free8, leg1, leg2, leg3, leg4, leg5, leg6, leg9, leg10, leg11, Int.cast_neg, Int.cast_ofNat, Int.cast_zero]
    ring

theorem bound (r : ℝ) (hr : 0 < r) (hu : r ≤ 2) :
    free8 (1-r^2/2) + 0 ≤ r⁻¹ :=
  have lo : ((0:ℕ):ℝ) - par.off ≤ r * 2^par.s := by
    simpa [par] using (mul_pos hr (by positivity : (0:ℝ) < 2^8)).le
  have hi : r ≤ ((lastCut 0 cut : ℝ) - par.off) / 2 ^ par.s := by
    rw [show lastCut 0 cut = 512 from rfl]
    norm_num [par]
    linarith
  have he := (checkPoly_sound par data 0 cut ok r
    ((div_le_iff₀ (by positivity : (0:ℝ) < 2^par.s)).mpr lo) hi).1
  have hq := he.trans_eq (eval r)
  (mul_le_mul_iff_right₀ hr).mp (by rw [mul_inv_cancel₀ hr.ne']; linarith only [hq])
end free8

end Thomson18.Anchors
