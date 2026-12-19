import T18.DrawingEmbedOrders

/-!
A split-only interface to the next verified prefix. The conclusion can be
fed to either the original deletion checker or a later optimized one.
-/
noncomputable section
namespace Thomson18.Generation.Orders

def Tail (n : ℕ) (frontier roots : List Graph) : Prop :=
  ∃ lists : ℕ → List Graph, lists n = frontier ∧ lists 18 = roots ∧
    ∀ k, n ≤ k → k < 18 → ∃ high, Priority.Layer high k (lists k) (lists (k+1))

theorem Tail.finish {n : ℕ} {frontier roots : List Graph} (h : Tail n frontier roots)
    (lo : 6 ≤ n) (hi : n ≤ 18) (prev : Priority.Reached n frontier) :
    Priority.Reached 18 roots :=
  have ⟨lists,base,last,levels⟩ := h
  have go : ∀ k, n ≤ k → k ≤ 18 → Priority.Reached k (lists k) :=
    fun k ge le => by
      induction k,ge using Nat.le_induction with
      | base => rw [base]; exact prev
      | succ k hk ih =>
        obtain ⟨flag,hf⟩ := levels k hk le
        exact (ih (by omega)).step (by omega) le hf
  last ▸ go 18 hi le_rfl

#print axioms Tail.finish
end Thomson18.Generation.Orders

