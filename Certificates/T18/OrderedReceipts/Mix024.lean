import T18.OrderedFusedSound
import T18.OrderedJobs.B024K1.Result
import T18.OrderedJobs.B024K2.Result
import T18.OrderedJobs.B024K3.Result
import T18.OrderedJobs.B024K4.Result
import T18.OrderedJobs.B024K5.Result
import T18.OrderedJobs.B024K6.Result

/-! The complete blocks of part 024, whose other blocks carry earlier exclusions.
Every selector refers to the corresponding block of the existing graph census. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Mix024
open Queue
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 50000
noncomputable def inputs : List Packet := [B024K1.unit, B024K2.unit, B024K3.unit, B024K4.unit, B024K5.unit, B024K6.unit]
theorem covered : ∀ u ∈ inputs, Full u :=
  (insertPacket (P := Full) B024K1.full
    (insertPacket (P := Full) B024K2.full
    (insertPacket (P := Full) B024K3.full
    (insertPacket (P := Full) B024K4.full
    (insertPacket (P := Full) B024K5.full
    (insertPacket (P := Full) B024K6.full
    (show ∀ u ∈ ([] : List Packet), Full u from fun _ e => nomatch e)))))))

noncomputable def blocks := inputs.map (fun u => u.parameters.b)

theorem ready (hc : ∀ X, Competitive X → Cover.Constraints X) : Ready blocks :=
  Fused.parts hc covered

theorem count :
    (ids B024K1.batches).length +
    (ids B024K2.batches).length +
    (ids B024K3.batches).length +
    (ids B024K4.batches).length +
    (ids B024K5.batches).length +
    (ids B024K6.batches).length = 21731 := by
  rw [B024K1.count, B024K2.count, B024K3.count, B024K4.count, B024K5.count, B024K6.count]
#print axioms count
#print axioms ready
end Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Mix024
