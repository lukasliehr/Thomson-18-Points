import T18.AnchorsLegendre
import CAP.UniPos.PolySound

noncomputable section
namespace Thomson18.Anchors
open Zonal
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
open CAP.UniPos Finset

def cap0 (x : ℝ) := (69506011659 / 80000000000) + (3101423268511 / 5000000000000) * P 1 x + (1015472912149 / 2500000000000) * P 2 x + (595249985099 / 2500000000000) * P 3 x + (18617836463 / 156250000000) * P 4 x + (464902863739 / 10000000000000) * P 5 x + (112029484613 / 10000000000000) * P 6 x + (5430944971 / 10000000000000) * P 7 x + (232377833 / 5000000000000) * P 8 x

namespace cap0
def par : PParams := ⟨17, 61, 61, 253, 8, 0, 0⟩
def data : ℕ := 0x1ffffd47ac3a304b000000000000000800135b2cabdf944000000000000001ffa17d5f492754100000000000000080facde9f00f3804000000000000001e908e0007ff9501000000000000000939d1a97e763c0040000000000000015fbdac85ec19001000000000000000b1309f07765c000400000000000000157dd53af3e30001246139ca8000000
def cut : List ℕ := [128, 192, 224, 225, 226, 228, 232, 240, 256, 320, 352, 368, 376, 378, 380, 384, 448, 464, 472, 474, 476, 480, 512]
theorem ok : checkPoly par data 0 cut = true := by decide +kernel
theorem eval (r : ℝ) :
    pEvalG par data r = 163840000000000000 * (1 - r * (cap0 (1-r^2/2) + 0)) :=
  have h0 : coefZG par data 0 = 163840000000000000 := by decide +kernel
  have h1 : coefZG par data 1 = -378607356575907840 := by decide +kernel
  have h2 : coefZG par data 2 = 0 := by decide +kernel
  have h3 : coefZG par data 3 = 443063470142488576 := by decide +kernel
  have h4 : coefZG par data 4 = 0 := by decide +kernel
  have h5 : coefZG par data 5 = -360871380572387328 := by decide +kernel
  have h6 : coefZG par data 6 = 0 := by decide +kernel
  have h7 : coefZG par data 7 = 176664387223582720 := by decide +kernel
  have h8 : coefZG par data 8 = 0 := by decide +kernel
  have h9 : coefZG par data 9 = -51713330322093440 := by decide +kernel
  have h10 : coefZG par data 10 = 0 := by decide +kernel
  have h11 : coefZG par data 11 = 8824393602033408 := by decide +kernel
  have h12 : coefZG par data 12 = 0 := by decide +kernel
  have h13 : coefZG par data 13 = -831321080776032 := by decide +kernel
  have h14 : coefZG par data 14 = 0 := by decide +kernel
  have h15 : coefZG par data 15 = 42564624826152 := by decide +kernel
  have h16 : coefZG par data 16 = 0 := by decide +kernel
  have h17 : coefZG par data 17 = -1495351355355 := by decide +kernel
  by
    unfold pEvalG
    rw [show par.n = 17 from rfl, sum_range_succ _ 17, sum_range_succ _ 16, sum_range_succ _ 15, sum_range_succ _ 14, sum_range_succ _ 13, sum_range_succ _ 12, sum_range_succ _ 11, sum_range_succ _ 10, sum_range_succ _ 9, sum_range_succ _ 8, sum_range_succ _ 7, sum_range_succ _ 6, sum_range_succ _ 5, sum_range_succ _ 4, sum_range_succ _ 3, sum_range_succ _ 2, sum_range_succ _ 1, sum_range_succ _ 0, sum_range_zero]
    simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, cap0, leg1, leg2, leg3, leg4, leg5, leg6, leg7, leg8, Int.cast_neg, Int.cast_ofNat, Int.cast_zero]
    ring

theorem bound (r : ℝ) (hr : 0 < r) (hu : r ≤ 2) :
    cap0 (1-r^2/2) + 0 ≤ r⁻¹ :=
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
end cap0

end Thomson18.Anchors
