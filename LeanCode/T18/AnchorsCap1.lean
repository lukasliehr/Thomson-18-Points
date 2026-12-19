import T18.AnchorsLegendre
import CAP.UniPos.PolySound

noncomputable section
namespace Thomson18.Anchors
open Zonal
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
open CAP.UniPos Finset

def cap1 (x : ℝ) := (4342255897259 / 5000000000000) + (6193453609603 / 10000000000000) * P 1 x + (2024647392463 / 5000000000000) * P 2 x + (2367213484971 / 10000000000000) * P 3 x + (1178077672093 / 10000000000000) * P 4 x + (226759646231 / 5000000000000) * P 5 x + (13035144763 / 1250000000000) * P 6 x + (549855853 / 2500000000000) * P 7 x + (109488849 / 5000000000000) * P 8 x

namespace cap1
def par : PParams := ⟨17, 61, 61, 236, 7, 0, 0⟩
def data : ℕ := 0x1ffffeb7e9d078db000000000000000800088f193927284000000000000001ffbfcb941e3884100000000000000080cf3c76fedd4c04000000000000001eb4307e92240101000000000000000928d030bd2ad400400000000000000164554aae3006001000000000000000b08e4254fb630004000000000000001586a1f503728001246139ca8000000
def cut : List ℕ := [64, 96, 112, 113, 114, 116, 120, 128, 160, 176, 184, 188, 189, 190, 192, 224, 232, 236, 237, 238, 240, 256]
theorem ok : checkPoly par data 0 cut = true := by decide +kernel
theorem eval (r : ℝ) :
    pEvalG par data r = 163840000000000000 * (1 - r * (cap1 (1-r^2/2) + 0)) :=
  have h0 : coefZG par data 0 = 163840000000000000 := by decide +kernel
  have h1 : coefZG par data 1 = -377368906920542208 := by decide +kernel
  have h2 : coefZG par data 2 = 0 := by decide +kernel
  have h3 : coefZG par data 3 = 437350861659463680 := by decide +kernel
  have h4 : coefZG par data 4 = 0 := by decide +kernel
  have h5 : coefZG par data 5 = -350530537028308992 := by decide +kernel
  have h6 : coefZG par data 6 = 0 := by decide +kernel
  have h7 : coefZG par data 7 = 167091001714124800 := by decide +kernel
  have h8 : coefZG par data 8 = 0 := by decide +kernel
  have h9 : coefZG par data 9 = -46698186046046080 := by decide +kernel
  have h10 : coefZG par data 10 = 0 := by decide +kernel
  have h11 : coefZG par data 11 = 7291475244853632 := by decide +kernel
  have h12 : coefZG par data 12 = 0 := by decide +kernel
  have h13 : coefZG par data 13 = -564751139486688 := by decide +kernel
  have h14 : coefZG par data 14 = 0 := by decide +kernel
  have h15 : coefZG par data 15 = 18821393043024 := by decide +kernel
  have h16 : coefZG par data 16 = 0 := by decide +kernel
  have h17 : coefZG par data 17 = -704560743315 := by decide +kernel
  by
    unfold pEvalG
    rw [show par.n = 17 from rfl, sum_range_succ _ 17, sum_range_succ _ 16, sum_range_succ _ 15, sum_range_succ _ 14, sum_range_succ _ 13, sum_range_succ _ 12, sum_range_succ _ 11, sum_range_succ _ 10, sum_range_succ _ 9, sum_range_succ _ 8, sum_range_succ _ 7, sum_range_succ _ 6, sum_range_succ _ 5, sum_range_succ _ 4, sum_range_succ _ 3, sum_range_succ _ 2, sum_range_succ _ 1, sum_range_succ _ 0, sum_range_zero]
    simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, cap1, leg1, leg2, leg3, leg4, leg5, leg6, leg7, leg8, Int.cast_neg, Int.cast_ofNat, Int.cast_zero]
    ring

theorem bound (r : ℝ) (hr : 0 < r) (hu : r ≤ 2) :
    cap1 (1-r^2/2) + 0 ≤ r⁻¹ :=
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
end cap1

end Thomson18.Anchors
