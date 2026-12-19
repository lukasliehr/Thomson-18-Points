import T18.AnchorsLegendre
import CAP.UniPos.PolySound

noncomputable section
namespace Thomson18.Anchors
open Zonal
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
open CAP.UniPos Finset

def free4 (x : ℝ) := (2172891649297 / 2500000000000) + (6202034098747 / 10000000000000) * P 1 x + (4051944772231 / 10000000000000) * P 2 x + (236907413669 / 1000000000000) * P 3 x + (1186889384881 / 10000000000000) * P 4 x + (464865379219 / 10000000000000) * P 5 x + (111178047143 / 10000000000000) * P 6 x + (17978905171 / 10000000000000) * P 9 x + (1001522387 / 500000000000) * P 10 x + (1181214289 / 1250000000000) * P 11 x

namespace free4
def par : PParams := ⟨23, 64, 64, 322, 8, 0, 0⟩
def data : ℕ := 0x80005ebb3e294e6380000000000000007ff7098bb981324b8000000000000000805ebe80c3f5262d80000000000000007dc33824f435e1d680000000000000008883d09a3612390080000000000000006ad272720923ef008000000000000000a2ce6815fecfa100800000000000000059958a7adbb4100080000000000000009ff1cb153d45900080000000000000006497d14e36712000800000000000000099983e0b0480800080000000000000006af7c9e7b546000089184e72a0000000
def cut : List ℕ := [128, 192, 208, 216, 220, 221, 222, 224, 256, 320, 352, 356, 360, 368, 384, 400, 408, 416, 448, 464, 472, 476, 480, 496, 504, 506, 507, 508, 512]
theorem ok : checkPoly par data 0 cut = true := by decide +kernel
theorem eval (r : ℝ) :
    pEvalG par data r = 655360000000000000 * (1 - r * (free4 (1-r^2/2) + 0)) :=
  have h0 : coefZG par data 0 = 655360000000000000 := by decide +kernel
  have h1 : coefZG par data 1 = -1515520752570990592 := by decide +kernel
  have h2 : coefZG par data 2 = 0 := by decide +kernel
  have h3 : coefZG par data 3 = 1844292264449310720 := by decide +kernel
  have h4 : coefZG par data 4 = 0 := by decide +kernel
  have h5 : coefZG par data 5 = -1974879777727635456 := by decide +kernel
  have h6 : coefZG par data 6 = 0 := by decide +kernel
  have h7 : coefZG par data 7 = 2301844176645754880 := by decide +kernel
  have h8 : coefZG par data 8 = 0 := by decide +kernel
  have h9 : coefZG par data 9 = -2768154135672647680 := by decide +kernel
  have h10 : coefZG par data 10 = 0 := by decide +kernel
  have h11 : coefZG par data 11 = 2508056486170566912 := by decide +kernel
  have h12 : coefZG par data 12 = 0 := by decide +kernel
  have h13 : coefZG par data 13 = -1526031489619988736 := by decide +kernel
  have h14 : coefZG par data 14 = 0 := by decide +kernel
  have h15 : coefZG par data 15 = 613563335003224320 := by decide +kernel
  have h16 : coefZG par data 16 = 0 := by decide +kernel
  have h17 : coefZG par data 17 = -161223430288055850 := by decide +kernel
  have h18 : coefZG par data 18 = 0 := by decide +kernel
  have h19 : coefZG par data 19 = 26668108063516205 := by decide +kernel
  have h20 : coefZG par data 20 = 0 := by decide +kernel
  have h21 : coefZG par data 21 = -2522779073039797 := by decide +kernel
  have h22 : coefZG par data 22 = 0 := by decide +kernel
  have h23 : coefZG par data 23 = 104158294789731 := by decide +kernel
  by
    unfold pEvalG
    rw [show par.n = 23 from rfl, sum_range_succ _ 23, sum_range_succ _ 22, sum_range_succ _ 21, sum_range_succ _ 20, sum_range_succ _ 19, sum_range_succ _ 18, sum_range_succ _ 17, sum_range_succ _ 16, sum_range_succ _ 15, sum_range_succ _ 14, sum_range_succ _ 13, sum_range_succ _ 12, sum_range_succ _ 11, sum_range_succ _ 10, sum_range_succ _ 9, sum_range_succ _ 8, sum_range_succ _ 7, sum_range_succ _ 6, sum_range_succ _ 5, sum_range_succ _ 4, sum_range_succ _ 3, sum_range_succ _ 2, sum_range_succ _ 1, sum_range_succ _ 0, sum_range_zero]
    simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, free4, leg1, leg2, leg3, leg4, leg5, leg6, leg9, leg10, leg11, Int.cast_neg, Int.cast_ofNat, Int.cast_zero]
    ring

theorem bound (r : ℝ) (hr : 0 < r) (hu : r ≤ 2) :
    free4 (1-r^2/2) + 0 ≤ r⁻¹ :=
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
end free4

end Thomson18.Anchors
