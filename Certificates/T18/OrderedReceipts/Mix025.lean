import T18.OrderedFusedSound
import T18.OrderedJobs.B025K0.Result
import T18.OrderedJobs.B025K1.Result
import T18.OrderedJobs.B025K2.Result
import T18.OrderedJobs.B025K4.Result
import T18.OrderedJobs.B025K5.Result
import T18.OrderedJobs.B025K6.Result

/-! The complete blocks of part 025, whose other blocks carry earlier exclusions.
Every selector refers to the corresponding block of the existing graph census. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Mix025
open Queue
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 50000
noncomputable def inputs : List Packet := [B025K0.unit, B025K1.unit, B025K2.unit, B025K4.unit, B025K5.unit, B025K6.unit]
theorem covered : ∀ u ∈ inputs, Full u :=
  (insertPacket (P := Full) B025K0.full
    (insertPacket (P := Full) B025K1.full
    (insertPacket (P := Full) B025K2.full
    (insertPacket (P := Full) B025K4.full
    (insertPacket (P := Full) B025K5.full
    (insertPacket (P := Full) B025K6.full
    (show ∀ u ∈ ([] : List Packet), Full u from fun _ e => nomatch e)))))))

noncomputable def blocks := inputs.map (fun u => u.parameters.b)

theorem ready (hc : ∀ X, Competitive X → Cover.Constraints X) : Ready blocks :=
  Fused.parts hc covered

theorem count :
    (ids B025K0.batches).length +
    (ids B025K1.batches).length +
    (ids B025K2.batches).length +
    (ids B025K4.batches).length +
    (ids B025K5.batches).length +
    (ids B025K6.batches).length = 22679 := by
  rw [B025K0.count, B025K1.count, B025K2.count, B025K4.count, B025K5.count, B025K6.count]
#print axioms count
#print axioms ready
end Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Mix025
