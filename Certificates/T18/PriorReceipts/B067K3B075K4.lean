import T18.PriorPacketsProof
import T18.PriorReceipts.B067K3B075K4Marks

noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.PriorB067K3B075K4
open Queue
set_option Elab.async false
theorem ready (hc : ∀ X, Competitive X → Cover.Constraints X) : Ready blocks :=
  Prior.Packets.ready hc (us := inputs) accepted
#print axioms ready
end Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.PriorB067K3B075K4
