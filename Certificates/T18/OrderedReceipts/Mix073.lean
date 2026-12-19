import T18.OrderedFusedSound
import T18.OrderedJobs.B073K0.Result
import T18.OrderedJobs.B073K1.Result
import T18.OrderedJobs.B073K2.Result
import T18.OrderedJobs.B073K3.Result
import T18.OrderedJobs.B073K4.Result
import T18.OrderedJobs.B073K5.Result
import T18.OrderedJobs.B073K6.Result

/-! The complete blocks of part 073, whose other blocks carry earlier exclusions.
Every selector refers to the corresponding block of the existing graph census. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Mix073
open Queue
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 50000
noncomputable def inputs : List Packet := [B073K0.unit, B073K1.unit, B073K2.unit, B073K3.unit, B073K4.unit, B073K5.unit, B073K6.unit]
theorem covered : ∀ u ∈ inputs, Full u :=
  (insertPacket (P := Full) B073K0.full
    (insertPacket (P := Full) B073K1.full
    (insertPacket (P := Full) B073K2.full
    (insertPacket (P := Full) B073K3.full
    (insertPacket (P := Full) B073K4.full
    (insertPacket (P := Full) B073K5.full
    (insertPacket (P := Full) B073K6.full
    (show ∀ u ∈ ([] : List Packet), Full u from fun _ e => nomatch e))))))))

noncomputable def blocks := inputs.map (fun u => u.parameters.b)

theorem ready (hc : ∀ X, Competitive X → Cover.Constraints X) : Ready blocks :=
  Fused.parts hc covered

theorem count :
    (ids B073K0.batches).length +
    (ids B073K1.batches).length +
    (ids B073K2.batches).length +
    (ids B073K3.batches).length +
    (ids B073K4.batches).length +
    (ids B073K5.batches).length +
    (ids B073K6.batches).length = 24600 := by
  rw [B073K0.count, B073K1.count, B073K2.count, B073K3.count, B073K4.count, B073K5.count, B073K6.count]
#print axioms count
#print axioms ready
end Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Mix073
