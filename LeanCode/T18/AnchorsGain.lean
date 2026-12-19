import T18.AnchorsLegendre
import CAP.UniPos.PolySound

noncomputable section
namespace Thomson18.Anchors
open Zonal
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
open CAP.UniPos Finset

def gain (x : ℝ) := (8683736304011 / 10000000000000) + (3088998912551 / 5000000000000) * P 1 x + (1004128930083 / 2500000000000) * P 2 x + (145702874443 / 625000000000) * P 3 x + (1157592460677 / 10000000000000) * P 4 x + (450153777721 / 10000000000000) * P 5 x + (107680674053 / 10000000000000) * P 6 x + (776913601 / 400000000000) * P 9 x + (1154575173 / 500000000000) * P 10 x + (13307394537 / 10000000000000) * P 11 x + (3501165939 / 10000000000000) * P 12 x

namespace gain
def par : PParams := ⟨25, 70, 70, 1150, 40, 0, 0⟩
def data : ℕ := 0x7fffde5d2d935c6e6e000000000000000008003acab1d69291b42000000000000000007fd268c6fcd3ed8c8200000000000000000814a0df4eedf5b33020000000000000000079fa26afdbac6b42020000000000000000092f314689556a6000200000000000000000574febe3b05027000200000000000000000bb546cc1fbf85300020000000000000000045892aa730f226000200000000000000000a9d1eb76b436d000020000000000000000062436727f0d4800002000000000000000009982e5dd20e0800002000000000000000006a31aa8980a8000002246139ca800000000
def cut : List ℕ := [652335717637]
theorem ok : checkPoly par data 0 cut = true := by decide +kernel
theorem eval (r : ℝ) :
    pEvalG par data r = 41943040000000000000 * (1 - r * (gain (1-r^2/2) + (198339123707 / 2000000000000))) :=
  have h0 : coefZG par data 0 = 41943040000000000000 := by decide +kernel
  have h1 : coefZG par data 1 = -100562386395510865920 := by decide +kernel
  have h2 : coefZG par data 2 = 0 := by decide +kernel
  have h3 : coefZG par data 3 = 117650197492652834816 := by decide +kernel
  have h4 : coefZG par data 4 = 0 := by decide +kernel
  have h5 : coefZG par data 5 = -137136356893208346624 := by decide +kernel
  have h6 : coefZG par data 6 = 0 := by decide +kernel
  have h7 : coefZG par data 7 = 192860705327982837760 := by decide +kernel
  have h8 : coefZG par data 8 = 0 := by decide +kernel
  have h9 : coefZG par data 9 = -269618501046995681280 := by decide +kernel
  have h10 : coefZG par data 10 = 0 := by decide +kernel
  have h11 : coefZG par data 11 = 273610337708370345984 := by decide +kernel
  have h12 : coefZG par data 12 = 0 := by decide +kernel
  have h13 : coefZG par data 13 = -187639390031792455680 := by decide +kernel
  have h14 : coefZG par data 14 = 0 := by decide +kernel
  have h15 : coefZG par data 15 = 87389283292033941504 := by decide +kernel
  have h16 : coefZG par data 16 = 0 := by decide +kernel
  have h17 : coefZG par data 17 = -27775480149836115840 := by decide +kernel
  have h18 : coefZG par data 18 = 0 := by decide +kernel
  have h19 : coefZG par data 19 = 5945733628500036800 := by decide +kernel
  have h20 : coefZG par data 20 = 0 := by decide +kernel
  have h21 : coefZG par data 21 = -821289284744289504 := by decide +kernel
  have h22 : coefZG par data 22 = 0 := by decide +kernel
  have h23 : coefZG par data 23 = 66193655228679888 := by decide +kernel
  have h24 : coefZG par data 24 = 0 := by decide +kernel
  have h25 : coefZG par data 25 = -2366924720235621 := by decide +kernel
  by
    unfold pEvalG
    rw [show par.n = 25 from rfl, sum_range_succ _ 25, sum_range_succ _ 24, sum_range_succ _ 23, sum_range_succ _ 22, sum_range_succ _ 21, sum_range_succ _ 20, sum_range_succ _ 19, sum_range_succ _ 18, sum_range_succ _ 17, sum_range_succ _ 16, sum_range_succ _ 15, sum_range_succ _ 14, sum_range_succ _ 13, sum_range_succ _ 12, sum_range_succ _ 11, sum_range_succ _ 10, sum_range_succ _ 9, sum_range_succ _ 8, sum_range_succ _ 7, sum_range_succ _ 6, sum_range_succ _ 5, sum_range_succ _ 4, sum_range_succ _ 3, sum_range_succ _ 2, sum_range_succ _ 1, sum_range_succ _ 0, sum_range_zero]
    simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, gain, leg1, leg2, leg3, leg4, leg5, leg6, leg9, leg10, leg11, leg12, Int.cast_neg, Int.cast_ofNat, Int.cast_zero]
    ring

theorem bound (r : ℝ) (hr : 0 < r) (hu : r ≤ (652335717637 / 1099511627776)) :
    gain (1-r^2/2) + (198339123707 / 2000000000000) ≤ r⁻¹ :=
  have lo : ((0:ℕ):ℝ) - par.off ≤ r * 2^par.s := by
    simpa [par] using (mul_pos hr (by positivity : (0:ℝ) < 2^40)).le
  have hi : r ≤ ((lastCut 0 cut : ℝ) - par.off) / 2 ^ par.s := by
    rw [show lastCut 0 cut = 652335717637 from rfl]
    norm_num [par]
    linarith
  have he := (checkPoly_sound par data 0 cut ok r
    ((div_le_iff₀ (by positivity : (0:ℝ) < 2^par.s)).mpr lo) hi).1
  have hq := he.trans_eq (eval r)
  (mul_le_mul_iff_right₀ hr).mp (by rw [mul_inv_cancel₀ hr.ne']; linarith only [hq])
end gain

end Thomson18.Anchors
