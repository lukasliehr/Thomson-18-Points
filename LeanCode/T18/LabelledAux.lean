import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import CAP.Core.PackedLemmas
import CAP.Wsos.Kron

/-! Two small parts of Lean4CAP that this project had not compiled (`CAP.Core.PackedMul` and
`CAP.Wsos.Layout`), copied without change of content so that the labelled checks do not
touch the shared library build.  The layout (6, 22, 28) is added. -/

namespace Thomson18.Labelled.Aux
open CAP
open Finset Polynomial

/-- The polynomial with the coefficients `f 0, …, f (n - 1)`. -/
noncomputable def packPoly (n : ℕ) (f : ℕ → ℕ) : ℕ[X] := ∑ i ∈ range n, C (f i) * X ^ i

theorem packPoly_eval (w n : ℕ) (f : ℕ → ℕ) : (packPoly n f).eval (2 ^ w) = packSum w n f := by
  simp [packPoly, packSum, eval_finsetSum, pow_mul]

theorem packPoly_coeff (n : ℕ) (f : ℕ → ℕ) (k : ℕ) :
    (packPoly n f).coeff k = if k < n then f k else 0 := by
  simp only [packPoly, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq (range n) k f]
  simp

theorem packPoly_natDegree_le (n : ℕ) (f : ℕ → ℕ) : (packPoly n f).natDegree ≤ n - 1 :=
  natDegree_sum_le_of_forall_le (range n) _ fun i hi =>
    (natDegree_C_mul_X_pow_le (f i) i).trans (by have := mem_range.mp hi; omega)

/-- The slot `k` of the product of two packed numbers. -/
def convAt (n m : ℕ) (f g : ℕ → ℕ) (k : ℕ) : ℕ :=
  ∑ i ∈ range (k + 1), (if i < n then f i else 0) * (if k - i < m then g (k - i) else 0)

theorem coeff_packPoly_mul (n m : ℕ) (f g : ℕ → ℕ) (k : ℕ) :
    (packPoly n f * packPoly m g).coeff k = convAt n m f g k := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact sum_congr rfl fun i _ => by rw [packPoly_coeff, packPoly_coeff]

/-- The product of two packed numbers is the packed number of the convolution. -/
theorem packSum_mul_packSum (w n m : ℕ) (f g : ℕ → ℕ) (hn : 0 < n) (hm : 0 < m) :
    packSum w n f * packSum w m g = packSum w (n + m - 1) (convAt n m f g) := by
  have hdeg : (packPoly n f * packPoly m g).natDegree < n + m - 1 := by
    have h1 := packPoly_natDegree_le n f
    have h2 := packPoly_natDegree_le m g
    have h3 := natDegree_mul_le (p := packPoly n f) (q := packPoly m g)
    omega
  rw [← packPoly_eval, ← packPoly_eval, ← eval_mul, eval_eq_sum_range' hdeg]
  unfold packSum
  exact sum_congr rfl fun k _ => by rw [coeff_packPoly_mul, pow_mul]

/-- A slot of the convolution is below `n * B` if every product of two slots is below `B`. -/
theorem convAt_lt (n m : ℕ) (f g : ℕ → ℕ) (B : ℕ) (hn : 0 < n) (hB : 0 < B)
    (h : ∀ i j, i < n → j < m → f i * g j < B) (k : ℕ) : convAt n m f g k < n * B := by
  have hterm : ∀ i ∈ range (k + 1),
      (if i < n then f i else 0) * (if k - i < m then g (k - i) else 0) ≤ if i < n then B - 1 else 0 := by
    intro i _
    by_cases hi : i < n
    · by_cases hj : k - i < m
      · rw [if_pos hi, if_pos hj, if_pos hi]
        have := h i (k - i) hi hj
        omega
      · rw [if_neg hj, mul_zero]
        exact Nat.zero_le _
    · rw [if_neg hi, zero_mul, if_neg hi]
  have hcard : ((range (k + 1)).filter (· < n)).card ≤ n := by
    calc ((range (k + 1)).filter (· < n)).card ≤ (range n).card :=
          card_le_card fun i hi => mem_range.mpr (mem_filter.mp hi).2
      _ = n := card_range n
  calc convAt n m f g k ≤ ∑ i ∈ range (k + 1), (if i < n then B - 1 else 0) := sum_le_sum hterm
    _ = ((range (k + 1)).filter (· < n)).card * (B - 1) := by
        rw [← sum_filter, sum_const, smul_eq_mul]
    _ ≤ n * (B - 1) := Nat.mul_le_mul_right _ hcard
    _ < n * B := (Nat.mul_lt_mul_left hn).mpr (by omega)

/-- **A scalar product in one slot.** For vectors `f` and `g` with `n` slots whose products are
below `B`, with `n * B ≤ 2 ^ w`, the slot `n - 1` of the product of the packed numbers is
`∑ i < n, f i * g (n - 1 - i)`. -/
theorem slot_mul_packSum (w n : ℕ) (f g : ℕ → ℕ) (B : ℕ) (hn : 0 < n) (hB : 0 < B) (hBw : n * B ≤ 2 ^ w)
    (h : ∀ i j, i < n → j < n → f i * g j < B) :
    slot w (packSum w n f * packSum w n g) (n - 1) = ∑ i ∈ range n, f i * g (n - 1 - i) := by
  rw [packSum_mul_packSum w n n f g hn hn,
    slot_packSum w (n + n - 1) _ (fun k _ => (convAt_lt n n f g B hn hB h k).trans_le hBw) (n - 1) (by omega)]
  unfold convAt
  rw [Nat.sub_add_cancel hn]
  exact sum_congr rfl fun i hi => by
    have := mem_range.mp hi
    rw [if_pos this, if_pos (by omega)]


end Thomson18.Labelled.Aux

namespace Thomson18.Labelled.Aux
open CAP CAP.Wsos
/-- The exponents `(b, c)` and `(b', c')` of `y` and `z` cannot occur in two monomials with the same slot. -/
def LayoutCase (D k1 k2 b c b' c' : ℕ) : Prop :=
  b + c ≤ D → b' + c' ≤ D → (b ≠ b' ∨ c ≠ c') →
    (k1 * b + k2 * c ≤ k1 * b' + k2 * c' → D - (b + c) < k1 * b' + k2 * c' - (k1 * b + k2 * c)) ∧
    (k1 * b' + k2 * c' < k1 * b + k2 * c → D - (b' + c') < k1 * b + k2 * c - (k1 * b' + k2 * c'))

instance (D k1 k2 b c b' c' : ℕ) : Decidable (LayoutCase D k1 k2 b c b' c') := by
  unfold LayoutCase
  infer_instance

/-- The test of a layout. -/
def layoutOk (D k1 k2 : ℕ) : Bool :=
  (List.range (D + 1)).all fun b => (List.range (D + 1)).all fun c => (List.range (D + 1)).all fun b' =>
    (List.range (D + 1)).all fun c' => decide (LayoutCase D k1 k2 b c b' c')

theorem layoutInj_of_ok {D k1 k2 : ℕ} (h : layoutOk D k1 k2 = true) : LayoutInj D k1 k2 := by
  intro a b c a' b' c' h1 h2 he
  have hall : LayoutCase D k1 k2 b c b' c' := by
    unfold layoutOk at h
    simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
    exact h b (by omega) c (by omega) b' (by omega) c' (by omega)
  unfold LayoutCase at hall
  by_cases hbc : b = b' ∧ c = c'
  · obtain ⟨rfl, rfl⟩ := hbc
    exact ⟨by omega, rfl, rfl⟩
  · have := hall (by omega) (by omega) (by omega)
    omega

set_option maxRecDepth 1000000 in
theorem layoutInj_8 : LayoutInj 8 37 45 := layoutInj_of_ok (by decide +kernel)

set_option maxRecDepth 1000000 in
theorem layoutInj_10 : LayoutInj 10 56 66 := layoutInj_of_ok (by decide +kernel)

set_option maxRecDepth 1000000 in
theorem layoutInj_6 : LayoutInj 6 22 28 := layoutInj_of_ok (by decide +kernel)

end Thomson18.Labelled.Aux
