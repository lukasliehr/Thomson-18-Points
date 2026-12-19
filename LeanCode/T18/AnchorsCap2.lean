import T18.AnchorsLegendre
import CAP.UniPos.PolySound

noncomputable section
namespace Thomson18.Anchors
open Zonal
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
open CAP.UniPos Finset

def cap2 (x : ℝ) := (8683533908143 / 10000000000000) + (619121522717 / 1000000000000) * P 1 x + (404619718991 / 1000000000000) * P 2 x + (2363699666937 / 10000000000000) * P 3 x + (23485142077 / 200000000000) * P 4 x + (112471151217 / 2500000000000) * P 5 x + (101311303631 / 10000000000000) * P 6 x + (119811151 / 2000000000000) * P 7 x + (4881977 / 500000000000) * P 8 x

namespace cap2
def par : PParams := ⟨17, 60, 60, 252, 8, 0, 0⟩
def data : ℕ := 0x7ffffdb6d71e2098000000000000008000338813ee72c8000000000000007ff39b2ce2c6c5080000000000000080bafeba7c4d5208000000000000007b0fb24cbb5d100800000000000000921c6effa54fa0080000000000000059851e20a6c7400800000000000000b0571adb59590008000000000000005624c364834800092309ce54000000
def cut : List ℕ := [128, 192, 208, 216, 220, 222, 223, 224, 256, 320, 352, 368, 376, 378, 380, 384, 448, 464, 472, 474, 476, 480, 512]
theorem ok : checkPoly par data 0 cut = true := by decide +kernel
theorem eval (r : ℝ) :
    pEvalG par data r = 81920000000000000 * (1 - r * (cap2 (1-r^2/2) + 0)) :=
  have h0 : coefZG par data 0 = 81920000000000000 := by decide +kernel
  have h1 : coefZG par data 1 = -188504438372794368 := by decide +kernel
  have h2 : coefZG par data 2 = 0 := by decide +kernel
  have h3 : coefZG par data 3 = 217705147887095808 := by decide +kernel
  have h4 : coefZG par data 4 = 0 := by decide +kernel
  have h5 : coefZG par data 5 = -173298554374425600 := by decide +kernel
  have h6 : coefZG par data 6 = 0 := by decide +kernel
  have h7 : coefZG par data 7 = 81565002268736000 := by decide +kernel
  have h8 : coefZG par data 8 = 0 := by decide +kernel
  have h9 : coefZG par data 9 = -22241862681767680 := by decide +kernel
  have h10 : coefZG par data 10 = 0 := by decide +kernel
  have h11 : coefZG par data 11 = 3289651410687264 := by decide +kernel
  have h12 : coefZG par data 12 = 0 := by decide +kernel
  have h13 : coefZG par data 13 = -218034850730928 := by decide +kernel
  have h14 : coefZG par data 14 = 0 := by decide +kernel
  have h15 : coefZG par data 15 = 3541221435180 := by decide +kernel
  have h16 : coefZG par data 16 = 0 := by decide +kernel
  have h17 : coefZG par data 17 = -157077609975 := by decide +kernel
  by
    unfold pEvalG
    rw [show par.n = 17 from rfl, sum_range_succ _ 17, sum_range_succ _ 16, sum_range_succ _ 15, sum_range_succ _ 14, sum_range_succ _ 13, sum_range_succ _ 12, sum_range_succ _ 11, sum_range_succ _ 10, sum_range_succ _ 9, sum_range_succ _ 8, sum_range_succ _ 7, sum_range_succ _ 6, sum_range_succ _ 5, sum_range_succ _ 4, sum_range_succ _ 3, sum_range_succ _ 2, sum_range_succ _ 1, sum_range_succ _ 0, sum_range_zero]
    simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, cap2, leg1, leg2, leg3, leg4, leg5, leg6, leg7, leg8, Int.cast_neg, Int.cast_ofNat, Int.cast_zero]
    ring

theorem bound (r : ℝ) (hr : 0 < r) (hu : r ≤ 2) :
    cap2 (1-r^2/2) + 0 ≤ r⁻¹ :=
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
end cap2

end Thomson18.Anchors
