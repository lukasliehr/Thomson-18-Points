import T18.OrderedFusedSound
import T18.OrderedJobs.B012K0.Result
import T18.OrderedJobs.B012K1.Result
import T18.OrderedJobs.B012K2.Result
import T18.OrderedJobs.B012K3.Result
import T18.OrderedJobs.B012K4.Result
import T18.OrderedJobs.B012K5.Result
import T18.OrderedJobs.B012K6.Result
import T18.OrderedJobs.B012K7.Result

/-! Complete original tag-ten coverage for part 012. Every selector refers to
the corresponding block of the existing graph census. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Part012
open Queue
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 50000
noncomputable def inputs : List Packet := [B012K0.unit, B012K1.unit, B012K2.unit, B012K3.unit, B012K4.unit, B012K5.unit, B012K6.unit, B012K7.unit]
theorem covered : ∀ u ∈ inputs, Full u :=
  (insertPacket (P := Full) B012K0.full
    (insertPacket (P := Full) B012K1.full
    (insertPacket (P := Full) B012K2.full
    (insertPacket (P := Full) B012K3.full
    (insertPacket (P := Full) B012K4.full
    (insertPacket (P := Full) B012K5.full
    (insertPacket (P := Full) B012K6.full
    (insertPacket (P := Full) B012K7.full
    (show ∀ u ∈ ([] : List Packet), Full u from fun _ e => nomatch e)))))))))

noncomputable def blocks := inputs.map (fun u => u.parameters.b)

theorem ready (hc : ∀ X, Competitive X → Cover.Constraints X) : Ready blocks :=
  Fused.parts hc covered

theorem count :
    (ids B012K0.batches).length +
    (ids B012K1.batches).length +
    (ids B012K2.batches).length +
    (ids B012K3.batches).length +
    (ids B012K4.batches).length +
    (ids B012K5.batches).length +
    (ids B012K6.batches).length +
    (ids B012K7.batches).length = 30997 := by
  rw [B012K0.count, B012K1.count, B012K2.count, B012K3.count, B012K4.count, B012K5.count, B012K6.count, B012K7.count]
#print axioms count
#print axioms ready
end Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Part012
