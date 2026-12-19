import T18.DrawingEmbedMasks
import T18.DrawingEmbedThrough12
import T18.DeleteWalk

/-! A continuation from a verified split frontier can use grouped rejections
or explicit preferred witnesses at each remaining order. The deletion phase
can stop a subtree using a proved lower bound on every possible first move. -/
noncomputable section
namespace Thomson18.Generation.Resume
open Drawing

def Layer (k : ℕ) (src dst : List Graph) : Prop :=
  (∃ high, Priority.Layer high k src dst) ∨ Priority.Projection.Layer k src dst

def Steps (n : ℕ) (frontier : List Graph) (xs : List Whole.Block) : Prop :=
  ∃ lists : ℕ → List Graph, lists n = frontier ∧
    (∀ k, n ≤ k → k < 18 → Layer k (lists k) (lists (k+1))) ∧
    Deletion.Trail.Walks xs (lists 18)

theorem finish {n : ℕ} {frontier : List Graph} {xs : List Whole.Block}
    (lo : 6 ≤ n) (hi : n ≤ 18) (prev : Priority.Reached n frontier)
    (h : Steps n frontier xs) : Cover.Traversal xs := by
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
  exact Deletion.Trail.traversal (reach 18 hi le_rfl) walk

abbrev FromTwelve (xs : List Whole.Block) := Steps 12 Through12.frontier xs
theorem from_twelve {xs : List Whole.Block} (h : FromTwelve xs) : Cover.Traversal xs :=
  finish (by decide) (by decide) Through12.reached h

#print axioms finish
#print axioms from_twelve
end Thomson18.Generation.Resume
