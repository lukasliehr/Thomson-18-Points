import T18.OrderedFusedSound
import T18.OrderedJobs.B051K0.Result
import T18.OrderedJobs.B051K1.Result
import T18.OrderedJobs.B051K2.Result
import T18.OrderedJobs.B051K3.Result
import T18.OrderedJobs.B051K4.Result
import T18.OrderedJobs.B051K5.Result
import T18.OrderedJobs.B051K6.Result
import T18.OrderedJobs.B051K7.Result

/-! Complete original tag-ten coverage for part 051. Every selector refers to
the corresponding block of the existing graph census. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Part051
open Queue
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 50000
noncomputable def inputs : List Packet := [B051K0.unit, B051K1.unit, B051K2.unit, B051K3.unit, B051K4.unit, B051K5.unit, B051K6.unit, B051K7.unit]
theorem covered : ∀ u ∈ inputs, Full u :=
  (insertPacket (P := Full) B051K0.full
    (insertPacket (P := Full) B051K1.full
    (insertPacket (P := Full) B051K2.full
    (insertPacket (P := Full) B051K3.full
    (insertPacket (P := Full) B051K4.full
    (insertPacket (P := Full) B051K5.full
    (insertPacket (P := Full) B051K6.full
    (insertPacket (P := Full) B051K7.full
    (show ∀ u ∈ ([] : List Packet), Full u from fun _ e => nomatch e)))))))))

noncomputable def blocks := inputs.map (fun u => u.parameters.b)

theorem ready (hc : ∀ X, Competitive X → Cover.Constraints X) : Ready blocks :=
  Fused.parts hc covered

theorem count :
    (ids B051K0.batches).length +
    (ids B051K1.batches).length +
    (ids B051K2.batches).length +
    (ids B051K3.batches).length +
    (ids B051K4.batches).length +
    (ids B051K5.batches).length +
    (ids B051K6.batches).length +
    (ids B051K7.batches).length = 29611 := by
  rw [B051K0.count, B051K1.count, B051K2.count, B051K3.count, B051K4.count, B051K5.count, B051K6.count, B051K7.count]
#print axioms count
#print axioms ready
end Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Part051
