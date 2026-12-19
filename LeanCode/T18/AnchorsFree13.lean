import T18.AnchorsLegendre
import CAP.UniPos.PolySound

noncomputable section
namespace Thomson18.Anchors
open Zonal
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
open CAP.UniPos Finset

def free13 (x : ℝ) := (543667608679 / 625000000000) + (3111081018111 / 5000000000000) * P 1 x + (1020169443317 / 2500000000000) * P 2 x + (1199558350477 / 5000000000000) * P 3 x + (605225831503 / 5000000000000) * P 4 x + (23896328799 / 500000000000) * P 5 x + (23071159393 / 2000000000000) * P 6 x + (2371561173 / 1250000000000) * P 9 x + (21212408399 / 10000000000000) * P 10 x + (2003000529 / 2000000000000) * P 11 x

namespace free13
def par : PParams := ⟨23, 67, 67, 325, 8, 0, 0⟩
def data : ℕ := 0x80006465f7f9362df00000000000000001ffda01d7f78e509840000000000000000806465198f598ff9100000000000000001f68487e675e957604000000000000000089053192b09c8d80100000000000000001a64714032d2c750040000000000000000a4d987c2624d38001000000000000000015d9676d9ee2cd80040000000000000000a18602566392f0001000000000000000018ed38bad5a950000400000000000000009a072c32b2a50000100000000000000001ab667df11ea40000448c2739500000000
def cut : List ℕ := [128, 192, 208, 216, 218, 219, 220, 224, 256, 320, 352, 356, 360, 368, 384, 400, 408, 416, 448, 464, 472, 476, 480, 496, 504, 506, 507, 508, 512]
theorem ok : checkPoly par data 0 cut = true := by decide +kernel
theorem eval (r : ℝ) :
    pEvalG par data r = 5242880000000000000 * (1 - r * (free13 (1-r^2/2) + 0)) :=
  have h0 : coefZG par data 0 = 5242880000000000000 := by decide +kernel
  have h1 : coefZG par data 1 = -12192093142089465856 := by decide +kernel
  have h2 : coefZG par data 2 = 0 := by decide +kernel
  have h3 : coefZG par data 3 = 15004130928641966080 := by decide +kernel
  have h4 : coefZG par data 4 = 0 := by decide +kernel
  have h5 : coefZG par data 5 = -16310041847145037824 := by decide +kernel
  have h6 : coefZG par data 6 = 0 := by decide +kernel
  have h7 : coefZG par data 7 = 19324966561534935040 := by decide +kernel
  have h8 : coefZG par data 8 = 0 := by decide +kernel
  have h9 : coefZG par data 9 = -23406071806599516160 := by decide +kernel
  have h10 : coefZG par data 10 = 0 := by decide +kernel
  have h11 : coefZG par data 11 = 21242421794034008064 := by decide +kernel
  have h12 : coefZG par data 12 = 0 := by decide +kernel
  have h13 : coefZG par data 13 = -12930353472383424000 := by decide +kernel
  have h14 : coefZG par data 14 = 0 := by decide +kernel
  have h15 : coefZG par data 15 = 5199841818583526400 := by decide +kernel
  have h16 : coefZG par data 16 = 0 := by decide +kernel
  have h17 : coefZG par data 17 = -1366543639126036800 := by decide +kernel
  have h18 : coefZG par data 18 = 0 := by decide +kernel
  have h19 : coefZG par data 19 = 226069264997318600 := by decide +kernel
  have h20 : coefZG par data 20 = 0 := by decide +kernel
  have h21 : coefZG par data 21 = -21388044064218832 := by decide +kernel
  have h22 : coefZG par data 22 = 0 := by decide +kernel
  have h23 : coefZG par data 23 = 883112918233455 := by decide +kernel
  by
    unfold pEvalG
    rw [show par.n = 23 from rfl, sum_range_succ _ 23, sum_range_succ _ 22, sum_range_succ _ 21, sum_range_succ _ 20, sum_range_succ _ 19, sum_range_succ _ 18, sum_range_succ _ 17, sum_range_succ _ 16, sum_range_succ _ 15, sum_range_succ _ 14, sum_range_succ _ 13, sum_range_succ _ 12, sum_range_succ _ 11, sum_range_succ _ 10, sum_range_succ _ 9, sum_range_succ _ 8, sum_range_succ _ 7, sum_range_succ _ 6, sum_range_succ _ 5, sum_range_succ _ 4, sum_range_succ _ 3, sum_range_succ _ 2, sum_range_succ _ 1, sum_range_succ _ 0, sum_range_zero]
    simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, free13, leg1, leg2, leg3, leg4, leg5, leg6, leg9, leg10, leg11, Int.cast_neg, Int.cast_ofNat, Int.cast_zero]
    ring

theorem bound (r : ℝ) (hr : 0 < r) (hu : r ≤ 2) :
    free13 (1-r^2/2) + 0 ≤ r⁻¹ :=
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
end free13

end Thomson18.Anchors
