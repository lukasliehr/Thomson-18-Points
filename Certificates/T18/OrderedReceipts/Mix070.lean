import T18.OrderedFusedSound
import T18.OrderedJobs.B070K0.Result
import T18.OrderedJobs.B070K2.Result
import T18.OrderedJobs.B070K3.Result
import T18.OrderedJobs.B070K4.Result
import T18.OrderedJobs.B070K5.Result
import T18.OrderedJobs.B070K6.Result
import T18.OrderedJobs.B070K7.Result

/-! The complete blocks of part 070, whose other blocks carry earlier exclusions.
Every selector refers to the corresponding block of the existing graph census. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Mix070
open Queue
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 50000
noncomputable def inputs : List Packet := [B070K0.unit, B070K2.unit, B070K3.unit, B070K4.unit, B070K5.unit, B070K6.unit, B070K7.unit]
theorem covered : ∀ u ∈ inputs, Full u :=
  (insertPacket (P := Full) B070K0.full
    (insertPacket (P := Full) B070K2.full
    (insertPacket (P := Full) B070K3.full
    (insertPacket (P := Full) B070K4.full
    (insertPacket (P := Full) B070K5.full
    (insertPacket (P := Full) B070K6.full
    (insertPacket (P := Full) B070K7.full
    (show ∀ u ∈ ([] : List Packet), Full u from fun _ e => nomatch e))))))))

noncomputable def blocks := inputs.map (fun u => u.parameters.b)

theorem ready (hc : ∀ X, Competitive X → Cover.Constraints X) : Ready blocks :=
  Fused.parts hc covered

theorem count :
    (ids B070K0.batches).length +
    (ids B070K2.batches).length +
    (ids B070K3.batches).length +
    (ids B070K4.batches).length +
    (ids B070K5.batches).length +
    (ids B070K6.batches).length +
    (ids B070K7.batches).length = 24736 := by
  rw [B070K0.count, B070K2.count, B070K3.count, B070K4.count, B070K5.count, B070K6.count, B070K7.count]
#print axioms count
#print axioms ready
end Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Mix070
