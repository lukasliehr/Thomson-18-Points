import T18.OrderedFusedSound
import T18.OrderedJobs.B064K1.Result
import T18.OrderedJobs.B064K2.Result
import T18.OrderedJobs.B064K3.Result
import T18.OrderedJobs.B064K4.Result
import T18.OrderedJobs.B064K5.Result
import T18.OrderedJobs.B064K6.Result
import T18.OrderedJobs.B064K7.Result

/-! The complete blocks of part 064, whose other blocks carry earlier exclusions.
Every selector refers to the corresponding block of the existing graph census. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Mix064
open Queue
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 50000
noncomputable def inputs : List Packet := [B064K1.unit, B064K2.unit, B064K3.unit, B064K4.unit, B064K5.unit, B064K6.unit, B064K7.unit]
theorem covered : ∀ u ∈ inputs, Full u :=
  (insertPacket (P := Full) B064K1.full
    (insertPacket (P := Full) B064K2.full
    (insertPacket (P := Full) B064K3.full
    (insertPacket (P := Full) B064K4.full
    (insertPacket (P := Full) B064K5.full
    (insertPacket (P := Full) B064K6.full
    (insertPacket (P := Full) B064K7.full
    (show ∀ u ∈ ([] : List Packet), Full u from fun _ e => nomatch e))))))))

noncomputable def blocks := inputs.map (fun u => u.parameters.b)

theorem ready (hc : ∀ X, Competitive X → Cover.Constraints X) : Ready blocks :=
  Fused.parts hc covered

theorem count :
    (ids B064K1.batches).length +
    (ids B064K2.batches).length +
    (ids B064K3.batches).length +
    (ids B064K4.batches).length +
    (ids B064K5.batches).length +
    (ids B064K6.batches).length +
    (ids B064K7.batches).length = 25027 := by
  rw [B064K1.count, B064K2.count, B064K3.count, B064K4.count, B064K5.count, B064K6.count, B064K7.count]
#print axioms count
#print axioms ready
end Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Mix064
