import T18.OrderedFusedSound
import T18.OrderedJobs.B017K0.Result
import T18.OrderedJobs.B017K2.Result
import T18.OrderedJobs.B017K4.Result
import T18.OrderedJobs.B017K5.Result
import T18.OrderedJobs.B017K6.Result
import T18.OrderedJobs.B017K7.Result

/-! The complete blocks of part 017, whose other blocks carry earlier exclusions.
Every selector refers to the corresponding block of the existing graph census. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Mix017
open Queue
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 50000
noncomputable def inputs : List Packet := [B017K0.unit, B017K2.unit, B017K4.unit, B017K5.unit, B017K6.unit, B017K7.unit]
theorem covered : ∀ u ∈ inputs, Full u :=
  (insertPacket (P := Full) B017K0.full
    (insertPacket (P := Full) B017K2.full
    (insertPacket (P := Full) B017K4.full
    (insertPacket (P := Full) B017K5.full
    (insertPacket (P := Full) B017K6.full
    (insertPacket (P := Full) B017K7.full
    (show ∀ u ∈ ([] : List Packet), Full u from fun _ e => nomatch e)))))))

noncomputable def blocks := inputs.map (fun u => u.parameters.b)

theorem ready (hc : ∀ X, Competitive X → Cover.Constraints X) : Ready blocks :=
  Fused.parts hc covered

theorem count :
    (ids B017K0.batches).length +
    (ids B017K2.batches).length +
    (ids B017K4.batches).length +
    (ids B017K5.batches).length +
    (ids B017K6.batches).length +
    (ids B017K7.batches).length = 22640 := by
  rw [B017K0.count, B017K2.count, B017K4.count, B017K5.count, B017K6.count, B017K7.count]
#print axioms count
#print axioms ready
end Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Mix017
