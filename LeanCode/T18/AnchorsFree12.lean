import T18.AnchorsLegendre
import CAP.UniPos.PolySound

noncomputable section
namespace Thomson18.Anchors
open Zonal
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
open CAP.UniPos Finset

def free12 (x : ℝ) := (1739670792893 / 2000000000000) + (97207405107 / 156250000000) * P 1 x + (1019861141809 / 2500000000000) * P 2 x + (479580781971 / 2000000000000) * P 3 x + (1209510956971 / 10000000000000) * P 4 x + (95478610889 / 2000000000000) * P 5 x + (57690847997 / 5000000000000) * P 6 x + (18576025529 / 10000000000000) * P 9 x + (20865487581 / 10000000000000) * P 10 x + (9747602203 / 10000000000000) * P 11 x

namespace free12
def par : PParams := ⟨23, 67, 67, 325, 8, 0, 0⟩
def data : ℕ := 0x800061b7b9f63ea4300000000000000001ffdafc5024f90b7c400000000000000008061e6312742ee2e100000000000000001f6bedc71cadfe9684000000000000000088cf75e92664f980100000000000000001a84d4273bc58f10040000000000000000a40c63659a0aad0010000000000000000160d911d17edbe80040000000000000000a1041e271d1bd0001000000000000000018f8d59d11ed480004000000000000000099fd79a6e3278000100000000000000001ab6c314cfaa40000448c2739500000000
def cut : List ℕ := [128, 192, 208, 216, 218, 219, 220, 224, 256, 320, 352, 356, 360, 368, 384, 400, 408, 416, 448, 464, 472, 476, 480, 496, 504, 506, 508, 512]
theorem ok : checkPoly par data 0 cut = true := by decide +kernel
theorem eval (r : ℝ) :
    pEvalG par data r = 5242880000000000000 * (1 - r * (free12 (1-r^2/2) + 0)) :=
  have h0 : coefZG par data 0 = 5242880000000000000 := by decide +kernel
  have h1 : coefZG par data 1 = -12188883978093592576 := by decide +kernel
  have h2 : coefZG par data 2 = 0 := by decide +kernel
  have h3 : coefZG par data 3 = 14982294221908344832 := by decide +kernel
  have h4 : coefZG par data 4 = 0 := by decide +kernel
  have h5 : coefZG par data 5 = -16205442799738748928 := by decide +kernel
  have h6 : coefZG par data 6 = 0 := by decide +kernel
  have h7 : coefZG par data 7 = 19032477251995074560 := by decide +kernel
  have h8 : coefZG par data 8 = 0 := by decide +kernel
  have h9 : coefZG par data 9 = -22936230769296158720 := by decide +kernel
  have h10 : coefZG par data 10 = 0 := by decide +kernel
  have h11 : coefZG par data 11 = 20780482984905369600 := by decide +kernel
  have h12 : coefZG par data 12 = 0 := by decide +kernel
  have h13 : coefZG par data 13 = -12638643274564640256 := by decide +kernel
  have h14 : coefZG par data 14 = 0 := by decide +kernel
  have h15 : coefZG par data 15 = 5078845733716085760 := by decide +kernel
  have h16 : coefZG par data 16 = 0 := by decide +kernel
  have h17 : coefZG par data 17 = -1333706627022335280 := by decide +kernel
  have h18 : coefZG par data 18 = 0 := by decide +kernel
  have h19 : coefZG par data 19 = 220449372219339120 := by decide +kernel
  have h20 : coefZG par data 20 = 0 := by decide +kernel
  have h21 : coefZG par data 21 = -20837255934241032 := by decide +kernel
  have h22 : coefZG par data 22 = 0 := by decide +kernel
  have h23 : coefZG par data 23 = 859533814658337 := by decide +kernel
  by
    unfold pEvalG
    rw [show par.n = 23 from rfl, sum_range_succ _ 23, sum_range_succ _ 22, sum_range_succ _ 21, sum_range_succ _ 20, sum_range_succ _ 19, sum_range_succ _ 18, sum_range_succ _ 17, sum_range_succ _ 16, sum_range_succ _ 15, sum_range_succ _ 14, sum_range_succ _ 13, sum_range_succ _ 12, sum_range_succ _ 11, sum_range_succ _ 10, sum_range_succ _ 9, sum_range_succ _ 8, sum_range_succ _ 7, sum_range_succ _ 6, sum_range_succ _ 5, sum_range_succ _ 4, sum_range_succ _ 3, sum_range_succ _ 2, sum_range_succ _ 1, sum_range_succ _ 0, sum_range_zero]
    simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, free12, leg1, leg2, leg3, leg4, leg5, leg6, leg9, leg10, leg11, Int.cast_neg, Int.cast_ofNat, Int.cast_zero]
    ring

theorem bound (r : ℝ) (hr : 0 < r) (hu : r ≤ 2) :
    free12 (1-r^2/2) + 0 ≤ r⁻¹ :=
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
end free12

end Thomson18.Anchors
