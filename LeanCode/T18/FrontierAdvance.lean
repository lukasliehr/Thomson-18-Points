import T18.FrontierReady
import T18.DeletePilot
import T18.DrawingEmbedThrough13

/-! Resume at a verified order and transfer the 34 closed deletion
certificates to a final list of roots in any order. -/
noncomputable section
namespace Thomson18.Generation.Resume

def Next (n : ℕ) (frontier : List Graph) (xs : List Whole.Block) : Prop :=
  ∃ lists : ℕ → List Graph, lists n = frontier ∧
    (∀ k, n ≤ k → k < 18 → Layer k (lists k) (lists (k+1))) ∧
    Deletion.Trail.Walks xs (Deletion.Trail.Pilot.remaining (lists 18))

theorem advance {n : ℕ} {frontier : List Graph} {xs : List Whole.Block}
    (lo : 6 ≤ n) (hi : n ≤ 18) (prev : Priority.Reached n frontier)
    (h : Next n frontier xs) : Cover.Traversal xs := by
  obtain ⟨lists,first,layers,other⟩ := h
  exact finish lo hi prev ⟨lists,first,layers,Deletion.Trail.Pilot.combine other⟩

theorem from_thirteen {xs : List Whole.Block} (h : Next 13 Through13.frontier xs) :
    Cover.Traversal xs :=
  advance (by decide) (by decide) Through13.reached h

#print axioms advance
#print axioms from_thirteen
end Thomson18.Generation.Resume
