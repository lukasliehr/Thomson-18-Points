import T18.QueueKernel
import T18.Basic

/-! The bit counts used by QueueKernel are cardinalities of the indicated
sets of labels. This link is independent of the contents of the certificates. -/

namespace Thomson18.Queue
open Finset
noncomputable section

theorem bits_eq (n k : ℕ) : bits n k = n / 2^k % 2 :=
  (Nat.one_and_eq_mod_two _).trans (congrArg (· % 2) (Nat.shiftRight_eq_div_pow _ _))

theorem bits_one_iff (n k : ℕ) : bits n k = 1 ↔ n.testBit k = true := by
  rw [bits_eq, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]

theorem bits_as_if (n k : ℕ) : bits n k = if n.testBit k then 1 else 0 :=
  if e : n.testBit k = true then (bits_one_iff n k).mpr e |>.trans (if_pos e).symm
  else
    have hn : n / 2^k % 2 ≠ 1 := fun h => e ((bits_one_iff _ _).mp ((bits_eq _ _).trans h))
    (bits_eq n k).trans ((Nat.mod_two_ne_one.mp hn).trans (if_neg e).symm)

theorem adjacent_iff (g : Nat) (i j : Vertex) :
    adjacent g i j = true ↔ (neighbors g i).testBit j.val = true := by
  rw [adjacent, Nat.beq_eq, bits_one_iff]

theorem pop_sum (n : ℕ) : ∀ m : ℕ, pop n m = ∑ k ∈ range m, bits n k
  | 0 => (sum_range_zero _).symm
  | m+1 => (congrArg (· + bits n m) (pop_sum n m)).trans (sum_range_succ _ _).symm

theorem pop_card (n : ℕ) {p : Vertex → Prop} [DecidablePred p]
    (h : ∀ k, n.testBit k.val = true ↔ p k) :
    pop n 18 = (univ.filter p).card :=
  calc
    _ = ∑ k : Fin 18, bits n k.val :=
      (pop_sum _ _).trans (Fin.sum_univ_eq_sum_range (bits n) 18).symm
    _ = ∑ k : Vertex, if p k then 1 else 0 := sum_congr rfl fun k _ => by
      simp only [bits_as_if, h k]
    _ = _ := by simpa only [Nat.cast_id] using sum_boole (R := ℕ) p univ

theorem degree_card (g : Nat) (i : Vertex) :
    pop (neighbors g i) 18 = (univ.filter fun k => adjacent g i k = true).card :=
  pop_card _ fun k => (adjacent_iff g i k).symm

theorem common_card (g : Nat) (i j : Vertex) :
    common g i j =
      (univ.filter fun k => adjacent g i k = true ∧ adjacent g j k = true).card :=
  pop_card ((neighbors g i) &&& (neighbors g j)) fun k => by
    rw [Nat.testBit_and, Bool.and_eq_true_iff, adjacent_iff, adjacent_iff]

end
end Thomson18.Queue
