import T18.WholeRef
import T18.TreeRoots

/-! Entry-by-entry identification of packed referral targets with
the full 3,503-element list checked by the first subdivision. -/
namespace Thomson18.Whole
noncomputable section

def agrees (w : Nat) : List Nat → Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun n => Nat.beq n 3503)
    (fun x _ go n => Nat.beq x (unpack w n) && go (Nat.succ n))

theorem referred {w : Nat} : ∀ {xs : List Nat} {n : Nat},
    agrees w xs n = true → ∀ {j}, n ≤ j → j < 3503 → unpack w j ∈ xs
  | [], n, hn, j, hlo, hhi =>
    have he : n = 3503 := Nat.beq_eq.mp hn
    False.elim (by omega)
  | x :: xs, n, hn, j, hlo, hhi =>
    have hs : Nat.beq x (unpack w n) = true ∧ agrees w xs (n+1) = true :=
      Bool.and_eq_true_iff.mp hn
    (Nat.eq_or_lt_of_le hlo).elim
      (fun e => List.mem_cons.mpr (.inl ((congrArg (unpack w) e.symm).trans (Nat.beq_eq.mp hs.1).symm)))
      (fun he => List.mem_cons_of_mem _ (referred hs.2 he hhi))

set_option maxRecDepth 50000
set_option maxHeartbeats 32000000
theorem agrees_roots : agrees rootWord Tree.roots 0 = true := by decide +kernel

theorem root_mem {j : Nat} (hj : j < 3503) : unpack rootWord j ∈ Tree.roots :=
  referred agrees_roots (Nat.zero_le _) hj
end
end Thomson18.Whole
