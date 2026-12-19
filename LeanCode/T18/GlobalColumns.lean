import T18.GlobalMonomials
import T18.GlobalFactors
import Mathlib.Tactic.FinCases

/-! Homogeneous power basis coefficients. Clearing by 128·Q¹¹ gives an
integer denominator and six integer numerator columns. -/
noncomputable section
namespace Thomson18.Zonal.Basis
open Finset

abbrev Column := ℕ → ℤ

def grid : ℤ := 16000000000
def common : ℤ := 128 * grid^11

def mix (c : ℤ) (f : Column) : Column := fun j => c * f j
def plus (f g : Column) : Column := fun j => f j + g j

def den (a b : ℤ) := mix (128 * grid^10) (mon1 a b)

def num (a b : ℤ) : ℕ → Column
  | 0 => mix common (mon0 a b)
  | 1 => plus (mix (-256*grid^10) (mon1 a b)) (mix (128*grid^8) (mon3 a b))
  | 2 => plus (mix (-256*grid^10) (mon1 a b)) (plus (mix (384*grid^8) (mon3 a b))
      (mix (-96*grid^6) (mon5 a b)))
  | 3 => plus (mix (-256*grid^10) (mon1 a b)) (plus (mix (768*grid^8) (mon3 a b))
      (plus (mix (-480*grid^6) (mon5 a b)) (mix (80*grid^4) (mon7 a b))))
  | 4 => plus (mix (-256*grid^10) (mon1 a b)) (plus (mix (1280*grid^8) (mon3 a b))
      (plus (mix (-1440*grid^6) (mon5 a b)) (plus (mix (560*grid^4) (mon7 a b))
        (mix (-70*grid^2) (mon9 a b)))))
  | 5 => plus (mix (-256*grid^10) (mon1 a b)) (plus (mix (1920*grid^8) (mon3 a b))
      (plus (mix (-3360*grid^6) (mon5 a b)) (plus (mix (2240*grid^4) (mon7 a b))
        (plus (mix (-630*grid^2) (mon9 a b)) (mix 63 (mon11 a b))))))
  | _ => fun _ => 0

def ev (x y : ℝ) (f : Column) : ℝ := ∑ j : J, wt x y j * (f j : ℝ)

theorem ev_plus (x y : ℝ) (f g : Column) : ev x y (plus f g) = ev x y f + ev x y g := by
  simp only [ev, plus, Int.cast_add, mul_add, sum_add_distrib]

theorem ev_mix (x y : ℝ) (c : ℤ) (f : Column) :
    ev x y (mix c f) = c * ∑ j : J, wt x y j * (f j : ℝ) := by
  simp only [ev, mix, Int.cast_mul, mul_sum, mul_left_comm]

theorem P2 (x : ℝ) : P 2 x = (3*x^2-1)/2 := by
  linear_combination (norm := (norm_num [P_zero, P_first]; ring)) (1/2)*legendre_rec 0 x

theorem P3 (x : ℝ) : P 3 x = (5*x^3-3*x)/2 := by
  linear_combination (norm := (norm_num [P_first, P2]; ring)) (1/3)*legendre_rec 1 x

theorem P4 (x : ℝ) : P 4 x = (35*x^4-30*x^2+3)/8 := by
  linear_combination (norm := (norm_num [P2,P3]; ring)) (1/4)*legendre_rec 2 x

theorem P5 (x : ℝ) : P 5 x = (63*x^5-70*x^3+15*x)/8 := by
  linear_combination (norm := (norm_num [P3,P4]; ring)) (1/5)*legendre_rec 3 x

section
variable {a b : ℤ} {x y r : ℝ} (hs : x+y = 1) (hr : a*x+b*y = grid*r)
include hs

theorem ev_base (a b : ℤ) : ev x y (num a b 0) = common := by
  rw [num, ev_mix, mon0_eval, hs, pow_zero, one_pow, one_mul, mul_one]

include hr

theorem ev_den : ev x y (den a b) = common*r := by
  simp only [den, ev_mix, mon1_eval, hs, hr, common, Int.cast_mul, Int.cast_pow,
    Int.cast_ofNat]
  ring

theorem ev_num (k : Fin 5) :
    ev x y (num a b (k.val+1)) = common * (-2*r*P (k.val+1) (1-r^2/2)) := by
  fin_cases k <;> norm_num [num, ev_plus, ev_mix, mon1_eval, mon3_eval, mon5_eval,
    mon7_eval, mon9_eval, mon11_eval, hs, hr, P_first, P2, P3, P4, P5, common] <;> ring

end

