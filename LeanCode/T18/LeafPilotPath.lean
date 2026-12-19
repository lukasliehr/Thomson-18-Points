import T18.LeafPilotData
import T18.LeafResult
import T18.CompactData

/-! Reconstruct the 153 runs of every submitted price directly from the
compact split words. Each accepted terminal box consumes its ordinal. -/
namespace Thomson18.Leaf.Pilot
open _root_.Thomson18.Tree
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000

def positioned (j : Nat) (b : Box) : Bool :=
  Nat.blt j 255 && Ordered.every fun p => b p.val == bounds (pointBox j) p.val

def walk : Nat → Nat → Nat → Box → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Box → Nat → Bool) (fun _ _ _ _ => false)
    (fun _ next n t b j =>
      if Nat.beq n 1 then positioned j b else
        (next (leftSize t) (leftCode t) (below b (axis t) (cut t)) j &&
         next (Nat.sub n (leftSize t)) (rightCode t) (above b (axis t) (cut t)) (j+leftSize t)))

theorem walk_sound {P : Nat → Box → Prop}
    (hp : ∀ j, j < 255 → ∀ b, Encodes (pointBox j) b → P j b)
    {d n t j : Nat} {b : Box} (h : walk d n t b j = true) : Leaves P d n t b j := by
  induction d generalizing n t j b
  case zero => exact nomatch h
  case succ d ih =>
    by_cases e : Nat.beq n 1 = true
    · simp only [walk, Leaves, if_pos e] at h ⊢
      exact let hi := Bool.and_eq_true_iff.mp h
            hp j (Nat.blt_eq.mp hi.1) b fun p => eq_of_beq (Ordered.every_sound hi.2 p)
    · simp only [walk, Leaves, if_neg e, Bool.and_eq_true] at h ⊢
      exact ⟨ih h.1,ih h.2⟩

theorem verified : walk 101 255 Compact.word_8c8277a1f745c469 full 0 = true :=
  by decide +kernel

end
end Thomson18.Leaf.Pilot

