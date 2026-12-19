import T18.OrderedFusedSound
import T18.OrderedJobs.B040K0.Result
import T18.OrderedJobs.B040K2.Result
import T18.OrderedJobs.B040K3.Result
import T18.OrderedJobs.B040K5.Result
import T18.OrderedJobs.B040K6.Result
import T18.OrderedJobs.B040K7.Result

/-! The complete blocks of part 040, whose other blocks carry earlier exclusions.
Every selector refers to the corresponding block of the existing graph census. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Mix040
open Queue
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 50000
noncomputable def inputs : List Packet := [B040K0.unit, B040K2.unit, B040K3.unit, B040K5.unit, B040K6.unit, B040K7.unit]
theorem covered : ∀ u ∈ inputs, Full u :=
  (insertPacket (P := Full) B040K0.full
    (insertPacket (P := Full) B040K2.full
    (insertPacket (P := Full) B040K3.full
    (insertPacket (P := Full) B040K5.full
    (insertPacket (P := Full) B040K6.full
    (insertPacket (P := Full) B040K7.full
    (show ∀ u ∈ ([] : List Packet), Full u from fun _ e => nomatch e)))))))

noncomputable def blocks := inputs.map (fun u => u.parameters.b)

theorem ready (hc : ∀ X, Competitive X → Cover.Constraints X) : Ready blocks :=
  Fused.parts hc covered

theorem count :
    (ids B040K0.batches).length +
    (ids B040K2.batches).length +
    (ids B040K3.batches).length +
    (ids B040K5.batches).length +
    (ids B040K6.batches).length +
    (ids B040K7.batches).length = 22312 := by
  rw [B040K0.count, B040K2.count, B040K3.count, B040K5.count, B040K6.count, B040K7.count]
#print axioms count
#print axioms ready
end Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Mix040
