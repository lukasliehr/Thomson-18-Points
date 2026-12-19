import T18.D5MiniPositiveProof
import T18.D5MiniB057

/-! Direct staging for every tag-10 entry of the first block of part 57. -/
noncomputable section
namespace Thomson18.Whole.Factor.Direct.Mini.B057
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 28000

theorem checked : Checked b := Positive.finish valid (by decide +kernel)

theorem closed : Checked (blocks57.getD 0 ⟨0,0,0⟩) := checked

#print axioms checked
#print axioms closed
end Thomson18.Whole.Factor.Direct.Mini.B057
