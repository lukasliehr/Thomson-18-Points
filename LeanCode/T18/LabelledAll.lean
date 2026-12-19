import T18.LabelledSoloAPairs
import T18.LabelledSoloBPairs
import T18.LabelledSoloCPairs
import T18.LabelledFlipBoxPairs
import T18.LabelledDeletionBoxPairs

/-! All five real inequalities from the checked polynomial certificates. -/
namespace Thomson18.Labelled

theorem local_identities : LocalIdentities :=
  ⟨K.SoloA.realized,K.SoloB.realized,K.SoloC.realized,K.FlipBox.realized,K.DeletionBox.realized⟩

theorem comparison_five : Five := five_of_local local_identities

theorem final_verified : Queue.FinalBounds :=
  final_bounds_of_local local_identities

#print axioms local_identities
#print axioms comparison_five
#print axioms final_verified
end Thomson18.Labelled
