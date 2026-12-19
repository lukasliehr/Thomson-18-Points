import T18.FrontierRefine
import T18.DeleteRangePilot

/-! Retire the 107 checked deletion keys while preserving
the option to reject groups of split replies by projection. -/
noncomputable section
namespace Thomson18.Generation.Resume

def Reduced (n : ℕ) (frontier : List Graph) (xs : List Whole.Block) : Prop :=
  ∃ lists : ℕ → List Graph, lists n = frontier ∧
    (∀ k, n ≤ k → k < 18 → Layer k (lists k) (lists (k+1))) ∧
    Deletion.Refine.Walks xs (Deletion.Strip.Pilot.remaining (lists 18))

theorem reduced_cover {n : ℕ} {frontier : List Graph} {xs : List Whole.Block}
    (lo : 6 ≤ n) (hi : n ≤ 18) (prev : Priority.Reached n frontier)
    (h : Reduced n frontier xs) : Cover.Traversal xs := by
  obtain ⟨lists,base,levels,walk⟩ := h
  have reach : ∀ k, n ≤ k → k ≤ 18 → Priority.Reached k (lists k) := by
    intro k ge le
    induction k,ge using Nat.le_induction with
    | base => rw [base]; exact prev
    | succ k hnk ih =>
      have earlier := ih (by omega)
      rcases levels k hnk le with ⟨_,h⟩ | h
      · exact earlier.step (by omega) le h
      · exact Priority.Projection.step earlier (by omega) le h
  exact Deletion.Strip.Pilot.traversal_of_remaining (reach 18 hi le_rfl) walk

#print axioms reduced_cover
end Thomson18.Generation.Resume
