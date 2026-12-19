import T18.PriorPacketsProof
import T18.PriorReceipts.B078K4B078K6B079K0B079K6B080K0B080K3B080K6B082K1Marks

noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.PriorB078K4B078K6B079K0B079K6B080K0B080K3B080K6B082K1
open Queue
set_option Elab.async false
theorem ready (hc : ∀ X, Competitive X → Cover.Constraints X) : Ready blocks :=
  Prior.Packets.ready hc (us := inputs) accepted
#print axioms ready
end Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.PriorB078K4B078K6B079K0B079K6B080K0B080K3B080K6B082K1
