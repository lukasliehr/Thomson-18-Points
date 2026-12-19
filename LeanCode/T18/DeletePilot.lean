import T18.DeletePaired

/-! Reuse the 34 checked seeds wherever they occur in the final split output. -/

noncomputable section
namespace Thomson18.Deletion.Trail.Pilot

variable {xs : List Whole.Block} {roots : List Graph}

def remaining (roots : List Graph) : List Graph :=
  roots.filter fun g => !(Paired.roots.contains g)

theorem combine (other : Walks xs (remaining roots)) : Walks xs roots :=
  fun g hg =>
    if doneG : g ∈ Paired.roots then Paired.assembled xs _ doneG
    else other g (List.mem_filter.mpr ⟨hg,by simp [doneG]⟩)

theorem traversal_of_remaining (generation : Generation.Priority.Reached 18 roots)
    (other : Walks xs (remaining roots)) : Cover.Traversal xs :=
  traversal generation (combine other)

#print axioms traversal_of_remaining
end Thomson18.Deletion.Trail.Pilot

