import T18.FactorCorrection

/-! Uniform univariate certificates for the two Gram prices. All variables are
integer fields except the single polynomial argument in the soundness proof. -/
noncomputable section
namespace Thomson18.Correction
open Prices CAP.UniPos CAP.Enum Finset

def params : PParams := ⟨9,96,96,800,64,2^64,0⟩

def linear (k : ℕ) : ℤ := width k
def intercept (k : ℕ) : ℤ := linear k + 2*(left k:ℤ) - 2000

def penalty (k : ℕ) (u v : ℤ) : ℕ → ℤ
  | 0 => 2^39*(4000*u*intercept k + v*(3*(intercept k)^2-4000000))
  | 1 => 2^39*(4000*u*linear k + v*6*intercept k*linear k)
  | 2 => 2^39*(3*v*(linear k)^2)
  | _ => 0

def entry (c : Column) (k : ℕ) (u v p : ℤ) (j : ℕ) :=
  8000000 * (coeff k (selected c k) j + (if j = 0 then c.loss-p else 0)) - penalty k u v j

def valid (c : Column) (k : ℕ) (u v p : ℤ) (w : Witness) :=
  allBelow (fun j => coefZG params w.poly j == entry c k u v p j) 10 &&
    stretch k w && checkPoly params w.poly w.start w.cuts

theorem linear_eq (i : ℕ) (t : ℝ) :
    (intercept i:ℝ) + (linear i:ℝ)*shift i t = 2000*t := by
  have h := width_pos i
  simp only [intercept,linear,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_ofNat,
    Int.cast_natCast,shift]
  field_simp
  ring

theorem penalty_eq (k : ℕ) (u v : ℤ) (t : ℝ) :
    ∑ j ∈ range 10, (penalty k u v j:ℝ) * shift k t ^ j = 8000000 * offset u v t := by
  have h := linear_eq k t
  norm_num [penalty,offset,sum_range_succ]
  linear_combination (2:ℝ)^39 * (4000*u + 3*v*((intercept k:ℝ)+linear k*shift k t+2000*t)) * h

theorem expansion {c : Column} {k : ℕ} {u v p : ℤ} {w : Witness}
    (h : valid c k u v p w = true) (t : ℝ) :
    pEvalG params w.poly (shift k t) = 8000000 *
      (-shareSum c k (shift k t) + ((c.loss:ℝ)-p) - offset u v t) :=
  let y := shift k t
  have ht : ∀ j ∈ range 10,
      (coefZG params w.poly j:ℝ)*y^j =
      8000000*(-((m0 k:ℝ)*(coefZG Prices.params (selected c k).zero j:ℝ)*y^j +
        (m1 k:ℝ)*(coefZG Prices.params (selected c k).one j:ℝ)*y^j +
        (common k:ℝ)*(coefZG Prices.params (selected c k).two j:ℝ)*y^j) +
        (if j = 0 then (c.loss:ℝ)-p else 0)) - (penalty k u v j:ℝ)*y^j :=
    fun j hj =>
      let h0 := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1
      let e := eq_of_beq ((allBelow_iff _ _).mp h0 j (mem_range.mp hj))
      by rw [e]; by_cases hz : j = 0 <;> simp [entry,coeff,hz] <;> ring
  calc
    _ = _ := sum_congr rfl ht
    _ = _ := by
      rw [sum_sub_distrib,penalty_eq]
      simp [y,shareSum, sum_add_distrib, sum_neg_distrib, ← mul_sum, pEvalG,
        show Prices.params.n+1=10 by rfl, mul_sub,mul_assoc]

theorem valid_bound {c : Column} {k : ℕ} {u v p : ℤ} {w : Witness}
    (h : valid c k u v p w = true) : Bound c k u v p :=
  fun t ht =>
    let ⟨h0,h1⟩ := Bool.and_eq_true_iff.mp h
    let he := on_interval (Bool.and_eq_true_iff.mp h0).2 ht
    let hz := (checkPoly_sound params w.poly w.start w.cuts h1 (shift k t) he.1 he.2).1
    by linarith only [hz,expansion h t]

end Thomson18.Correction

