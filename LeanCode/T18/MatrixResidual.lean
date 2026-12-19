import T18.MatrixData

/-!
# Residual inequalities for the triangular witness

The intermediate integer bounds in this lemma come from
Lean4CAP/CAP/PSD/Sound.lean, check_sound. We expose them here so the
final statement can give a numerical row margin as well as positivity.
-/
noncomputable section
namespace Thomson18.LocalMatrix
open CAP CAP.PSD Finset

theorem residual_of_check (P : Params) (rows cols : ℕ) (h : check P rows cols = true) :
    (∀ i j : Fin P.n, i ≠ j →
       |(2 : ℤ) ^ P.p2 * gram P rows i j - ∑ k, factor P cols i k * factor P cols j k| ≤ 2 ^ P.e) ∧
    (∀ i : Fin P.n, ((P.n : ℤ) - 1) * 2 ^ P.e <
       (2 : ℤ) ^ P.p2 * gram P rows i i - ∑ k, factor P cols i k * factor P cols i k) := by

  obtain ⟨hpar, hrows⟩ := rowOk_of_check P rows cols h
  have hP := ok_of_paramsOk P hpar
  have hdata := fun i (hi : i < P.n) => data_bounds P hP rows cols hi (hrows i hi)
  have hrow := fun i (hi : i < P.n) => row_sound P hP rows cols hi (hdata i hi).1
    (fun k hk => (hdata k (lt_of_le_of_lt hk hi)).2) (hrows i hi)
  -- the entries above the diagonal
  have hoff : ∀ i j : ℕ, i < j → j < P.n →
      |(2 : ℤ) ^ P.p2 * dataEntry P rows i j - lsum P cols i (j - i)| ≤ 2 ^ P.e := by
    intro i j hij hj
    obtain ⟨h2, h3⟩ := (hrow i (hij.trans hj)).2 (j - i - 1) (by omega)
    have e : j - i - 1 + 1 = j - i := by omega
    rw [e] at h2 h3
    have hr := resid_eq P rows cols i (j - i)
    unfold dataEntry
    rw [hr, abs_le]
    zify at h2 h3
    have hE : (2 : ℤ) ^ (P.e + 1) = 2 * 2 ^ P.e := by ring
    constructor <;> linarith
  -- the diagonal entries
  have hdiag : ∀ i : ℕ, i < P.n →
      ((P.n : ℤ) - 1) * 2 ^ P.e < (2 : ℤ) ^ P.p2 * (2 * dataEntry P rows i i) - lsum P cols i 0 := by
    intro i hi
    have hd := (hrow i hi).1
    have hr := resid_eq P rows cols i 0
    have h1n : 1 ≤ P.n := by omega
    zify [h1n] at hd
    have e0 : dataEntry P rows i i = (triEnt P.w P.n rows i 0 : ℤ) - 2 ^ (P.a - 1) := by
      unfold dataEntry
      rw [Nat.sub_self]
    have e1 : (2 : ℤ) ^ (P.p2 + (P.a - 1)) = 2 ^ P.p2 * 2 ^ (P.a - 1) := pow_add _ _ _
    rw [e0]
    linarith
  constructor
  · have key : ∀ i j : Fin P.n, i < j →
        |(2 : ℤ) ^ P.p2 * gram P rows i j - ∑ k, factor P cols i k * factor P cols j k|
          ≤ 2 ^ P.e := by
      intro i j hlt
      have hlt' : (i : ℕ) < j := Fin.lt_def.mp hlt
      have h1 := hoff i j hlt' j.isLt
      have h2 : gram P rows i j = dataEntry P rows i j := by
        unfold gram
        rw [if_neg hlt.ne, if_pos hlt]
      have h3 : ∑ k, factor P cols i k * factor P cols j k = lsum P cols i (j - i) :=
        factor_sum P cols hlt'.le j.isLt
      rw [h2, h3]
      exact h1
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact key i j hlt
    · have h1 := key j i hgt
      have h3 : ∑ k, factor P cols i k * factor P cols j k
          = ∑ k, factor P cols j k * factor P cols i k :=
        Finset.sum_congr rfl fun k _ => mul_comm _ _
      rw [gram_symm P rows i j, h3]
      exact h1
  · intro i
    have h1 := hdiag i i.isLt
    have h2 : gram P rows i i = 2 * dataEntry P rows i i := by
      unfold gram
      rw [if_pos rfl]
    have h3 : ∑ k, factor P cols i k * factor P cols i k = lsum P cols i 0 := by
      have := factor_sum P cols (le_refl (i : ℕ)) i.isLt
      rwa [Nat.sub_self] at this
    rw [h2, h3]
    exact h1

end Thomson18.LocalMatrix
