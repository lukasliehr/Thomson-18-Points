import T18.OrderedFusedSound
import T18.OrderedJobs.B033K0.Result
import T18.OrderedJobs.B033K1.Result
import T18.OrderedJobs.B033K2.Result
import T18.OrderedJobs.B033K3.Result
import T18.OrderedJobs.B033K4.Result
import T18.OrderedJobs.B033K5.Result
import T18.OrderedJobs.B033K6.Result
import T18.OrderedJobs.B033K7.Result

/-! Complete original tag-ten coverage for part 033. Every selector refers to
the corresponding block of the existing graph census. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Part033
open Queue
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 50000
noncomputable def inputs : List Packet := [B033K0.unit, B033K1.unit, B033K2.unit, B033K3.unit, B033K4.unit, B033K5.unit, B033K6.unit, B033K7.unit]
theorem covered : ∀ u ∈ inputs, Full u :=
  (insertPacket (P := Full) B033K0.full
    (insertPacket (P := Full) B033K1.full
    (insertPacket (P := Full) B033K2.full
    (insertPacket (P := Full) B033K3.full
    (insertPacket (P := Full) B033K4.full
    (insertPacket (P := Full) B033K5.full
    (insertPacket (P := Full) B033K6.full
    (insertPacket (P := Full) B033K7.full
    (show ∀ u ∈ ([] : List Packet), Full u from fun _ e => nomatch e)))))))))

noncomputable def blocks := inputs.map (fun u => u.parameters.b)

theorem ready (hc : ∀ X, Competitive X → Cover.Constraints X) : Ready blocks :=
  Fused.parts hc covered

theorem count :
    (ids B033K0.batches).length +
    (ids B033K1.batches).length +
    (ids B033K2.batches).length +
    (ids B033K3.batches).length +
    (ids B033K4.batches).length +
    (ids B033K5.batches).length +
    (ids B033K6.batches).length +
    (ids B033K7.batches).length = 30046 := by
  rw [B033K0.count, B033K1.count, B033K2.count, B033K3.count, B033K4.count, B033K5.count, B033K6.count, B033K7.count]
#print axioms count
#print axioms ready
end Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Part033
