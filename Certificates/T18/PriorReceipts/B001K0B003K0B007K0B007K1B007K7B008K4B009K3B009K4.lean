import T18.PriorPacketsProof
import T18.PriorReceipts.B001K0B003K0B007K0B007K1B007K7B008K4B009K3B009K4Marks

noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.PriorB001K0B003K0B007K0B007K1B007K7B008K4B009K3B009K4
open Queue
set_option Elab.async false
theorem ready (hc : ∀ X, Competitive X → Cover.Constraints X) : Ready blocks :=
  Prior.Packets.ready hc (us := inputs) accepted
#print axioms ready
end Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.PriorB001K0B003K0B007K0B007K1B007K7B008K4B009K3B009K4
