import T18.OrderedFusedSound
import T18.OrderedJobs.B032K0.Result
import T18.OrderedJobs.B032K1.Result
import T18.OrderedJobs.B032K2.Result
import T18.OrderedJobs.B032K4.Result
import T18.OrderedJobs.B032K5.Result
import T18.OrderedJobs.B032K6.Result
import T18.OrderedJobs.B032K7.Result

/-! The complete blocks of part 032, whose other blocks carry earlier exclusions.
Every selector refers to the corresponding block of the existing graph census. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Mix032
open Queue
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 50000
noncomputable def inputs : List Packet := [B032K0.unit, B032K1.unit, B032K2.unit, B032K4.unit, B032K5.unit, B032K6.unit, B032K7.unit]
theorem covered : ∀ u ∈ inputs, Full u :=
  (insertPacket (P := Full) B032K0.full
    (insertPacket (P := Full) B032K1.full
    (insertPacket (P := Full) B032K2.full
    (insertPacket (P := Full) B032K4.full
    (insertPacket (P := Full) B032K5.full
    (insertPacket (P := Full) B032K6.full
    (insertPacket (P := Full) B032K7.full
    (show ∀ u ∈ ([] : List Packet), Full u from fun _ e => nomatch e))))))))

noncomputable def blocks := inputs.map (fun u => u.parameters.b)

theorem ready (hc : ∀ X, Competitive X → Cover.Constraints X) : Ready blocks :=
  Fused.parts hc covered

theorem count :
    (ids B032K0.batches).length +
    (ids B032K1.batches).length +
    (ids B032K2.batches).length +
    (ids B032K4.batches).length +
    (ids B032K5.batches).length +
    (ids B032K6.batches).length +
    (ids B032K7.batches).length = 25417 := by
  rw [B032K0.count, B032K1.count, B032K2.count, B032K4.count, B032K5.count, B032K6.count, B032K7.count]
#print axioms count
#print axioms ready
end Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Mix032
