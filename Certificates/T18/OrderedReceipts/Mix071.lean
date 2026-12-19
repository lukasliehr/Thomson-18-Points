import T18.OrderedFusedSound
import T18.OrderedJobs.B071K0.Result
import T18.OrderedJobs.B071K1.Result
import T18.OrderedJobs.B071K2.Result
import T18.OrderedJobs.B071K6.Result
import T18.OrderedJobs.B071K7.Result

/-! The complete blocks of part 071, whose other blocks carry earlier exclusions.
Every selector refers to the corresponding block of the existing graph census. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Mix071
open Queue
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 50000
noncomputable def inputs : List Packet := [B071K0.unit, B071K1.unit, B071K2.unit, B071K6.unit, B071K7.unit]
theorem covered : ∀ u ∈ inputs, Full u :=
  (insertPacket (P := Full) B071K0.full
    (insertPacket (P := Full) B071K1.full
    (insertPacket (P := Full) B071K2.full
    (insertPacket (P := Full) B071K6.full
    (insertPacket (P := Full) B071K7.full
    (show ∀ u ∈ ([] : List Packet), Full u from fun _ e => nomatch e))))))

noncomputable def blocks := inputs.map (fun u => u.parameters.b)

theorem ready (hc : ∀ X, Competitive X → Cover.Constraints X) : Ready blocks :=
  Fused.parts hc covered

theorem count :
    (ids B071K0.batches).length +
    (ids B071K1.batches).length +
    (ids B071K2.batches).length +
    (ids B071K6.batches).length +
    (ids B071K7.batches).length = 18365 := by
  rw [B071K0.count, B071K1.count, B071K2.count, B071K6.count, B071K7.count]
#print axioms count
#print axioms ready
end Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Mix071
