import T18.OrderedFusedSound
import T18.OrderedJobs.B035K0.Result
import T18.OrderedJobs.B035K1.Result
import T18.OrderedJobs.B035K2.Result
import T18.OrderedJobs.B035K3.Result
import T18.OrderedJobs.B035K4.Result
import T18.OrderedJobs.B035K5.Result
import T18.OrderedJobs.B035K6.Result
import T18.OrderedJobs.B035K7.Result

/-! Complete original tag-ten coverage for part 035. Every selector refers to
the corresponding block of the existing graph census. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Part035
open Queue
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 50000
noncomputable def inputs : List Packet := [B035K0.unit, B035K1.unit, B035K2.unit, B035K3.unit, B035K4.unit, B035K5.unit, B035K6.unit, B035K7.unit]
theorem covered : ∀ u ∈ inputs, Full u :=
  (insertPacket (P := Full) B035K0.full
    (insertPacket (P := Full) B035K1.full
    (insertPacket (P := Full) B035K2.full
    (insertPacket (P := Full) B035K3.full
    (insertPacket (P := Full) B035K4.full
    (insertPacket (P := Full) B035K5.full
    (insertPacket (P := Full) B035K6.full
    (insertPacket (P := Full) B035K7.full
    (show ∀ u ∈ ([] : List Packet), Full u from fun _ e => nomatch e)))))))))

noncomputable def blocks := inputs.map (fun u => u.parameters.b)

theorem ready (hc : ∀ X, Competitive X → Cover.Constraints X) : Ready blocks :=
  Fused.parts hc covered

theorem count :
    (ids B035K0.batches).length +
    (ids B035K1.batches).length +
    (ids B035K2.batches).length +
    (ids B035K3.batches).length +
    (ids B035K4.batches).length +
    (ids B035K5.batches).length +
    (ids B035K6.batches).length +
    (ids B035K7.batches).length = 29974 := by
  rw [B035K0.count, B035K1.count, B035K2.count, B035K3.count, B035K4.count, B035K5.count, B035K6.count, B035K7.count]
#print axioms count
#print axioms ready
end Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Part035
