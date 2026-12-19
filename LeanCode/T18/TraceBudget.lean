import T18.FactorPair
import T18.GlobalV05

/-! A single bound on the trace already used in the objective implies the
packing budget for every distinct pair. The field for the constant term
costs 2^30, leaving strictly less than 15 * 2^30 for all harmonic terms. -/
noncomputable section
namespace Thomson18.TraceBudget
open Finset Matrix
set_option Elab.async false
set_option maxHeartbeats 700000

theorem scalar (a b : ℤ) : 2 * |a*b| ≤ a*a+b*b := by
  rw [abs_eq_max_neg]
  rcases le_total (a*b) (-(a*b)) with h|h
  · rw [max_eq_right h]; nlinarith only [sq_nonneg (a+b)]
  · rw [max_eq_left h]; nlinarith only [sq_nonneg (a-b)]

variable {ρ : Type} [Fintype ρ]

theorem two_columns (A : Matrix ρ Label ℤ) {i j : Label} (h : i ≠ j) :
    2 * |(Aᵀ * A) i j| ≤ ∑ k, (Aᵀ * A) k k := by
  calc
    _ = 2 * |∑ k, A k i * A k j| := by rw [Matrix.mul_apply]; rfl
    _ ≤ 2 * ∑ k, |A k i * A k j| :=
      mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by norm_num)
    _ ≤ ∑ k, (A k i*A k i + A k j*A k j) := by
      rw [mul_sum]
      exact sum_le_sum fun k _ => scalar _ _
    _ = (Aᵀ * A) i i + (Aᵀ * A) j j := by simp [Matrix.mul_apply,sum_add_distrib]
    _ = ∑ k ∈ ({i,j} : Finset Label), (Aᵀ * A) k k := by rw [sum_pair h]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun k _ _ => by
      rw [Matrix.mul_apply]
      exact sum_nonneg fun l _ => mul_self_nonneg (A l k)

variable {D : Type} [Fintype D] {R : D → Type} [∀ k, Fintype (R k)]

def mass (F : ∀ k, Matrix (R k) Label ℤ) := ∑ k, ∑ i, ((F k)ᵀ * F k) i i

theorem all_pairs {F : ∀ k, Matrix (R k) Label ℤ} (ht : mass F < 30*2^30)
    (i j : Label) (h : i < j) :
    ∑ k, |((F k)ᵀ * F k) i j| < 15*2^30 := by
  have hx : 2 * (∑ k, |((F k)ᵀ * F k) i j|) ≤ mass F := by
    rw [mul_sum]
    exact sum_le_sum fun k _ => two_columns (F k) h.ne
  omega

open FactorReplay

theorem packed {F : ∀ k, Matrix (R k) Label ℤ} (ht : mass F < 30*2^30)
    (i j : Label) (h : i < j) (v : Fin 6 → ℕ)
    (he : (∑ k, |weight v (some k)|) = ∑ k, |((F k)ᵀ * F k) i j|) :
    S6 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) + 2*debit v < 119185342464 := by
  have hb := he.trans_lt (all_pairs ht i j h)
  simp only [S6_eq,debit,loss,FactorReplay.neg,Nat.sub_eq,FactorReplay.sum6,weight,abs_nat] at hb ⊢
  omega

#print axioms all_pairs
#print axioms packed
end Thomson18.TraceBudget
