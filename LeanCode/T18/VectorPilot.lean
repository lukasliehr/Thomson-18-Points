import T18.VectorShared

/-! Transfer earlier one-family certificates to their actual block positions. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector
open Queue FamilyGroup
set_option Elab.async false

theorem pilot_piece {r : FamilyGroup.Record} (h : FamilyGroup.Verified r) :
    Covers r.block r.indices := by
  intro i hi
  have hs : Staged (key r.block i) :=
    FamilyGroup.covered h (List.mem_map.mpr ⟨i,hi,rfl⟩)
  exact simple hs

#print axioms pilot_piece
end Thomson18.Whole.Factor.Permute.Vector
