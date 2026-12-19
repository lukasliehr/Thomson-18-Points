import T18.OrderedFusedSound
import T18.OrderedJobs.B030K0.Result
import T18.OrderedJobs.B030K1.Result
import T18.OrderedJobs.B030K2.Result
import T18.OrderedJobs.B030K3.Result
import T18.OrderedJobs.B030K4.Result
import T18.OrderedJobs.B030K5.Result
import T18.OrderedJobs.B030K6.Result
import T18.OrderedJobs.B030K7.Result

/-! Complete original tag-ten coverage for part 030. Every selector refers to
the corresponding block of the existing graph census. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Part030
open Queue
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 50000
noncomputable def inputs : List Packet := [B030K0.unit, B030K1.unit, B030K2.unit, B030K3.unit, B030K4.unit, B030K5.unit, B030K6.unit, B030K7.unit]
theorem covered : ∀ u ∈ inputs, Full u :=
  (insertPacket (P := Full) B030K0.full
    (insertPacket (P := Full) B030K1.full
    (insertPacket (P := Full) B030K2.full
    (insertPacket (P := Full) B030K3.full
    (insertPacket (P := Full) B030K4.full
    (insertPacket (P := Full) B030K5.full
    (insertPacket (P := Full) B030K6.full
    (insertPacket (P := Full) B030K7.full
    (show ∀ u ∈ ([] : List Packet), Full u from fun _ e => nomatch e)))))))))

noncomputable def blocks := inputs.map (fun u => u.parameters.b)

theorem ready (hc : ∀ X, Competitive X → Cover.Constraints X) : Ready blocks :=
  Fused.parts hc covered

theorem count :
    (ids B030K0.batches).length +
    (ids B030K1.batches).length +
    (ids B030K2.batches).length +
    (ids B030K3.batches).length +
    (ids B030K4.batches).length +
    (ids B030K5.batches).length +
    (ids B030K6.batches).length +
    (ids B030K7.batches).length = 29331 := by
  rw [B030K0.count, B030K1.count, B030K2.count, B030K3.count, B030K4.count, B030K5.count, B030K6.count, B030K7.count]
#print axioms count
#print axioms ready
end Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Part030
