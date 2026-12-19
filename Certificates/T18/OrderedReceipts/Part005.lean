import T18.OrderedFusedSound
import T18.OrderedJobs.B005K0.Result
import T18.OrderedJobs.B005K1.Result

/-! Complete original tag-ten coverage for part 005. Every selector refers to
the corresponding block of the existing graph census. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Part005
open Queue
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 50000
noncomputable def inputs : List Packet := [B005K0.unit, B005K1.unit]
theorem covered : ∀ u ∈ inputs, Full u :=
  (insertPacket (P := Full) B005K0.full
    (insertPacket (P := Full) B005K1.full
    (show ∀ u ∈ ([] : List Packet), Full u from fun _ e => nomatch e)))

noncomputable def blocks := inputs.map (fun u => u.parameters.b)

theorem ready (hc : ∀ X, Competitive X → Cover.Constraints X) : Ready blocks :=
  Fused.parts hc covered

theorem count :
    (ids B005K0.batches).length +
    (ids B005K1.batches).length = 5246 := by
  rw [B005K0.count, B005K1.count]
#print axioms count
#print axioms ready
end Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Part005
