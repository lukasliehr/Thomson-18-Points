import T18.OrderedFusedSound
import T18.OrderedJobs.B036K0.Result
import T18.OrderedJobs.B036K1.Result
import T18.OrderedJobs.B036K2.Result
import T18.OrderedJobs.B036K4.Result
import T18.OrderedJobs.B036K6.Result
import T18.OrderedJobs.B036K7.Result

/-! The complete blocks of part 036, whose other blocks carry earlier exclusions.
Every selector refers to the corresponding block of the existing graph census. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Mix036
open Queue
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 50000
noncomputable def inputs : List Packet := [B036K0.unit, B036K1.unit, B036K2.unit, B036K4.unit, B036K6.unit, B036K7.unit]
theorem covered : ∀ u ∈ inputs, Full u :=
  (insertPacket (P := Full) B036K0.full
    (insertPacket (P := Full) B036K1.full
    (insertPacket (P := Full) B036K2.full
    (insertPacket (P := Full) B036K4.full
    (insertPacket (P := Full) B036K6.full
    (insertPacket (P := Full) B036K7.full
    (show ∀ u ∈ ([] : List Packet), Full u from fun _ e => nomatch e)))))))

noncomputable def blocks := inputs.map (fun u => u.parameters.b)

theorem ready (hc : ∀ X, Competitive X → Cover.Constraints X) : Ready blocks :=
  Fused.parts hc covered

theorem count :
    (ids B036K0.batches).length +
    (ids B036K1.batches).length +
    (ids B036K2.batches).length +
    (ids B036K4.batches).length +
    (ids B036K6.batches).length +
    (ids B036K7.batches).length = 22723 := by
  rw [B036K0.count, B036K1.count, B036K2.count, B036K4.count, B036K6.count, B036K7.count]
#print axioms count
#print axioms ready
end Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Mix036
