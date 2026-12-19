import T18.OrderedBasis
import T18.GlobalColumns

/-! Exact homogeneous coefficients for degrees one to six. -/
noncomputable section
namespace Thomson18.Ordered.D6
open Finset Zonal
open Zonal.Basis (P2 P3 P4 P5)
set_option maxHeartbeats 2000000

abbrev Column := ℕ → ℤ
def D : ℤ := 32000000000
def common : ℤ := 512 * D^13
def mix (c : ℤ) (f : Column) : Column := fun j => c * f j
def plus (f g : Column) : Column := fun j => f j + g j
def den (a b : ℤ) := mix (512 * D^12) (mon1 a b)
def num (a b : ℤ) : ℕ → Column
  | 0 => mix common (mon0 a b)
  | 1 => (plus (mix (-1024*D^12) (mon1 a b)) (mix (512*D^10) (mon3 a b)))
  | 2 => (plus (mix (-1024*D^12) (mon1 a b)) (plus (mix (1536*D^10) (mon3 a b)) (mix (-384*D^8) (mon5 a b))))
  | 3 => (plus (mix (-1024*D^12) (mon1 a b)) (plus (mix (3072*D^10) (mon3 a b)) (plus (mix (-1920*D^8) (mon5 a b)) (mix (320*D^6) (mon7 a b)))))
  | 4 => (plus (mix (-1024*D^12) (mon1 a b)) (plus (mix (5120*D^10) (mon3 a b)) (plus (mix (-5760*D^8) (mon5 a b)) (plus (mix (2240*D^6) (mon7 a b)) (mix (-280*D^4) (mon9 a b))))))
  | 5 => (plus (mix (-1024*D^12) (mon1 a b)) (plus (mix (7680*D^10) (mon3 a b)) (plus (mix (-13440*D^8) (mon5 a b)) (plus (mix (8960*D^6) (mon7 a b)) (plus (mix (-2520*D^4) (mon9 a b)) (mix (252*D^2) (mon11 a b)))))))
  | 6 => (plus (mix (-1024*D^12) (mon1 a b)) (plus (mix (10752*D^10) (mon3 a b)) (plus (mix (-26880*D^8) (mon5 a b)) (plus (mix (26880*D^6) (mon7 a b)) (plus (mix (-12600*D^4) (mon9 a b)) (plus (mix (2772*D^2) (mon11 a b)) (mix (-231) (mon13 a b))))))))
  | _ => fun _ => 0

def ev (x y : ℝ) (f : Column) : ℝ := ∑ j : J, wt x y j * (f j : ℝ)

theorem ev_plus (x y : ℝ) (f g : Column) : ev x y (plus f g) = ev x y f + ev x y g := by
  simp only [ev, plus, Int.cast_add, mul_add, sum_add_distrib]

theorem ev_mix (x y : ℝ) (c : ℤ) (f : Column) :
    ev x y (mix c f) = c * ∑ j : J, wt x y j * (f j : ℝ) := by
  simp only [ev, mix, Int.cast_mul, mul_sum, mul_left_comm]

theorem P6 (x : ℝ) :
    P 6 x = (231*x^6-315*x^4+105*x^2-5)/16 := by
  linear_combination (norm := (norm_num [P4, P5]; ring)) (1/6)*legendre_rec 4 x

section
variable {a b : ℤ} {x y r : ℝ} (hs : x+y = 1) (hr : a*x+b*y = D*r)
include hs

theorem ev_base (a b : ℤ) : ev x y (num a b 0) = common := by
  rw [num, ev_mix, mon0_eval, hs, pow_zero, one_pow, one_mul, mul_one]

include hr

theorem ev_den : ev x y (den a b) = common*r := by
  simp only [den, ev_mix, mon1_eval, hs, hr, common, Int.cast_mul, Int.cast_pow,
    Int.cast_ofNat]
  ring

theorem ev_num (k : Fin 6) :
    ev x y (num a b (k.val+1)) = common * (-2*r*P (k.val+1) (1-r^2/2)) := by
  fin_cases k <;> norm_num [num, ev_plus, ev_mix, mon1_eval, mon3_eval, mon5_eval,
    mon7_eval, mon9_eval, mon11_eval, mon13_eval, hs, hr, P_first, P2, P3, P4, P5, P6, common] <;> ring

end


end Thomson18.Ordered.D6
