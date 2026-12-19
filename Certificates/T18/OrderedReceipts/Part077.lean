import T18.OrderedFusedSound
import T18.OrderedJobs.B077K0.Result
import T18.OrderedJobs.B077K1.Result
import T18.OrderedJobs.B077K2.Result
import T18.OrderedJobs.B077K3.Result
import T18.OrderedJobs.B077K4.Result
import T18.OrderedJobs.B077K5.Result
import T18.OrderedJobs.B077K6.Result
import T18.OrderedJobs.B077K7.Result

/-! Eight fully disjoint original blocks in part 077.
The Fused direct arithmetic and the corrected trit checks share the same
whole-block completeness criterion. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Part077
open Queue
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

noncomputable def inputs : List Packet := [B077K0.unit, B077K1.unit, B077K2.unit, B077K3.unit, B077K4.unit, B077K5.unit, B077K6.unit, B077K7.unit]
theorem covered : ∀ x ∈ inputs, Full x :=
  (insertPacket (P := Full) B077K0.full
    (insertPacket (P := Full) B077K1.full
    (insertPacket (P := Full) B077K2.full
    (insertPacket (P := Full) B077K3.full
    (insertPacket (P := Full) B077K4.full
    (insertPacket (P := Full) B077K5.full
    (insertPacket (P := Full) B077K6.full
    (insertPacket (P := Full) B077K7.full
    (show ∀ x ∈ ([] : List Packet), Full x from fun _ h => nomatch h)))))))))

noncomputable def blocks := inputs.map (fun u => u.parameters.b)

theorem ready (hc : ∀ X, Competitive X → Cover.Constraints X) : Ready blocks :=
  Fused.parts hc covered

theorem count :
    (ids B077K0.batches).length +
    (ids B077K1.batches).length +
    (ids B077K2.batches).length +
    (ids B077K3.batches).length +
    (ids B077K4.batches).length +
    (ids B077K5.batches).length +
    (ids B077K6.batches).length +
    (ids B077K7.batches).length = 28661 := by
  rw [B077K0.count, B077K1.count, B077K2.count, B077K3.count, B077K4.count, B077K5.count, B077K6.count, B077K7.count] <;> rfl

#print axioms count
#print axioms ready
end Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Part077
