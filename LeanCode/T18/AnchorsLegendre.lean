import T18.GlobalFactors

noncomputable section
namespace Thomson18.Anchors
open Zonal
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

theorem leg0 (x : ℝ) : P 0 x = 1 := P_zero x
theorem leg1 (x : ℝ) : P 1 x = x := P_first x

theorem leg2 (x : ℝ) : P 2 x = ((-1 / 2)) * x^0 + ((3 / 2)) * x^2 :=
  have hr : (2:ℝ) * P 2 x = 3*x*P 1 x - 1*P 0 x := by
    convert legendre_rec 0 x using 2 <;> norm_num
  mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
    (hr.trans (by rw [leg1, leg0]; ring))

theorem leg3 (x : ℝ) : P 3 x = ((-3 / 2)) * x^1 + ((5 / 2)) * x^3 :=
  have hr : (3:ℝ) * P 3 x = 5*x*P 2 x - 2*P 1 x := by
    convert legendre_rec 1 x using 2 <;> norm_num
  mul_left_cancel₀ (by norm_num : (3:ℝ) ≠ 0)
    (hr.trans (by rw [leg2, leg1]; ring))

theorem leg4 (x : ℝ) : P 4 x = ((3 / 8)) * x^0 + ((-15 / 4)) * x^2 + ((35 / 8)) * x^4 :=
  have hr : (4:ℝ) * P 4 x = 7*x*P 3 x - 3*P 2 x := by
    convert legendre_rec 2 x using 2 <;> norm_num
  mul_left_cancel₀ (by norm_num : (4:ℝ) ≠ 0)
    (hr.trans (by rw [leg3, leg2]; ring))

theorem leg5 (x : ℝ) : P 5 x = ((15 / 8)) * x^1 + ((-35 / 4)) * x^3 + ((63 / 8)) * x^5 :=
  have hr : (5:ℝ) * P 5 x = 9*x*P 4 x - 4*P 3 x := by
    convert legendre_rec 3 x using 2 <;> norm_num
  mul_left_cancel₀ (by norm_num : (5:ℝ) ≠ 0)
    (hr.trans (by rw [leg4, leg3]; ring))

theorem leg6 (x : ℝ) : P 6 x = ((-5 / 16)) * x^0 + ((105 / 16)) * x^2 + ((-315 / 16)) * x^4 + ((231 / 16)) * x^6 :=
  have hr : (6:ℝ) * P 6 x = 11*x*P 5 x - 5*P 4 x := by
    convert legendre_rec 4 x using 2 <;> norm_num
  mul_left_cancel₀ (by norm_num : (6:ℝ) ≠ 0)
    (hr.trans (by rw [leg5, leg4]; ring))

theorem leg7 (x : ℝ) : P 7 x = ((-35 / 16)) * x^1 + ((315 / 16)) * x^3 + ((-693 / 16)) * x^5 + ((429 / 16)) * x^7 :=
  have hr : (7:ℝ) * P 7 x = 13*x*P 6 x - 6*P 5 x := by
    convert legendre_rec 5 x using 2 <;> norm_num
  mul_left_cancel₀ (by norm_num : (7:ℝ) ≠ 0)
    (hr.trans (by rw [leg6, leg5]; ring))

theorem leg8 (x : ℝ) : P 8 x = ((35 / 128)) * x^0 + ((-315 / 32)) * x^2 + ((3465 / 64)) * x^4 + ((-3003 / 32)) * x^6 + ((6435 / 128)) * x^8 :=
  have hr : (8:ℝ) * P 8 x = 15*x*P 7 x - 7*P 6 x := by
    convert legendre_rec 6 x using 2 <;> norm_num
  mul_left_cancel₀ (by norm_num : (8:ℝ) ≠ 0)
    (hr.trans (by rw [leg7, leg6]; ring))

theorem leg9 (x : ℝ) : P 9 x = ((315 / 128)) * x^1 + ((-1155 / 32)) * x^3 + ((9009 / 64)) * x^5 + ((-6435 / 32)) * x^7 + ((12155 / 128)) * x^9 :=
  have hr : (9:ℝ) * P 9 x = 17*x*P 8 x - 8*P 7 x := by
    convert legendre_rec 7 x using 2 <;> norm_num
  mul_left_cancel₀ (by norm_num : (9:ℝ) ≠ 0)
    (hr.trans (by rw [leg8, leg7]; ring))

theorem leg10 (x : ℝ) : P 10 x = ((-63 / 256)) * x^0 + ((3465 / 256)) * x^2 + ((-15015 / 128)) * x^4 + ((45045 / 128)) * x^6 + ((-109395 / 256)) * x^8 + ((46189 / 256)) * x^10 :=
  have hr : (10:ℝ) * P 10 x = 19*x*P 9 x - 9*P 8 x := by
    convert legendre_rec 8 x using 2 <;> norm_num
  mul_left_cancel₀ (by norm_num : (10:ℝ) ≠ 0)
    (hr.trans (by rw [leg9, leg8]; ring))

theorem leg11 (x : ℝ) : P 11 x = ((-693 / 256)) * x^1 + ((15015 / 256)) * x^3 + ((-45045 / 128)) * x^5 + ((109395 / 128)) * x^7 + ((-230945 / 256)) * x^9 + ((88179 / 256)) * x^11 :=
  have hr : (11:ℝ) * P 11 x = 21*x*P 10 x - 10*P 9 x := by
    convert legendre_rec 9 x using 2 <;> norm_num
  mul_left_cancel₀ (by norm_num : (11:ℝ) ≠ 0)
    (hr.trans (by rw [leg10, leg9]; ring))

theorem leg12 (x : ℝ) : P 12 x = ((231 / 1024)) * x^0 + ((-9009 / 512)) * x^2 + ((225225 / 1024)) * x^4 + ((-255255 / 256)) * x^6 + ((2078505 / 1024)) * x^8 + ((-969969 / 512)) * x^10 + ((676039 / 1024)) * x^12 :=
  have hr : (12:ℝ) * P 12 x = 23*x*P 11 x - 11*P 10 x := by
    convert legendre_rec 10 x using 2 <;> norm_num
  mul_left_cancel₀ (by norm_num : (12:ℝ) ≠ 0)
    (hr.trans (by rw [leg11, leg10]; ring))

end Thomson18.Anchors
