import T18.Prior067Marks
import T18.Prior067Done
import T18.PriorPacketsProof

/-! The packet supplies 3,180 fresh exclusions. The remaining 332
come from seven earlier pilots and cohort certificates. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.B067K2
open Queue
set_option Elab.async false
set_option maxRecDepth 62000
set_option maxHeartbeats 1200000

theorem known (hc : ∀ X, Competitive X → Cover.Constraints X) :
    Done (keys packet) := Fused.done hc (u := packet) Fused.B067K2.paid

theorem fromSeven (hc : ∀ X, Competitive X → Cover.Constraints X) :
    Ready [params.b] :=
  have hm : marked params.b (ids packet.batches ++ Prior.Catalog.slots Prior.B067K2.b)
      = true := marks
  have hm' : marked params.b (ids packet.batches ++ Prior.B067K2.old) = true := by
    rw [Prior.B067K2.selected] at hm
    exact hm
  Prior.receipt (u := packet) (old := Prior.B067K2.old) (known hc) Prior.B067K2.seen hm'

theorem ready (hc : ∀ X, Competitive X → Cover.Constraints X) :
    Ready [params.b] := Prior.Packets.ready hc (us := [packet]) accepted

#print axioms known
#print axioms fromSeven
#print axioms ready
end Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.B067K2
