import T18.OrderedFusedSound
import T18.OrderedJobs.B034K0.Result
import T18.OrderedJobs.B034K1.Result
import T18.OrderedJobs.B034K2.Result
import T18.OrderedJobs.B034K3.Result
import T18.OrderedJobs.B034K4.Result
import T18.OrderedJobs.B034K5.Result
import T18.OrderedJobs.B034K6.Result
import T18.OrderedJobs.B034K7.Result

/-! Complete original tag-ten coverage for part 034. Every selector refers to
the corresponding block of the existing graph census. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Part034
open Queue
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 50000
noncomputable def inputs : List Packet := [B034K0.unit, B034K1.unit, B034K2.unit, B034K3.unit, B034K4.unit, B034K5.unit, B034K6.unit, B034K7.unit]
theorem covered : ∀ u ∈ inputs, Full u :=
  (insertPacket (P := Full) B034K0.full
    (insertPacket (P := Full) B034K1.full
    (insertPacket (P := Full) B034K2.full
    (insertPacket (P := Full) B034K3.full
    (insertPacket (P := Full) B034K4.full
    (insertPacket (P := Full) B034K5.full
    (insertPacket (P := Full) B034K6.full
    (insertPacket (P := Full) B034K7.full
    (show ∀ u ∈ ([] : List Packet), Full u from fun _ e => nomatch e)))))))))

noncomputable def blocks := inputs.map (fun u => u.parameters.b)

theorem ready (hc : ∀ X, Competitive X → Cover.Constraints X) : Ready blocks :=
  Fused.parts hc covered

theorem count :
    (ids B034K0.batches).length +
    (ids B034K1.batches).length +
    (ids B034K2.batches).length +
    (ids B034K3.batches).length +
    (ids B034K4.batches).length +
    (ids B034K5.batches).length +
    (ids B034K6.batches).length +
    (ids B034K7.batches).length = 29432 := by
  rw [B034K0.count, B034K1.count, B034K2.count, B034K3.count, B034K4.count, B034K5.count, B034K6.count, B034K7.count]
#print axioms count
#print axioms ready
end Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Part034
