import T18.OrderedFusedSound
import T18.OrderedJobs.B038K0.Result
import T18.OrderedJobs.B038K1.Result
import T18.OrderedJobs.B038K2.Result
import T18.OrderedJobs.B038K3.Result
import T18.OrderedJobs.B038K4.Result
import T18.OrderedJobs.B038K5.Result
import T18.OrderedJobs.B038K6.Result
import T18.OrderedJobs.B038K7.Result

/-! Complete original tag-ten coverage for part 038. Every selector refers to
the corresponding block of the existing graph census. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Part038
open Queue
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 50000
noncomputable def inputs : List Packet := [B038K0.unit, B038K1.unit, B038K2.unit, B038K3.unit, B038K4.unit, B038K5.unit, B038K6.unit, B038K7.unit]
theorem covered : ∀ u ∈ inputs, Full u :=
  (insertPacket (P := Full) B038K0.full
    (insertPacket (P := Full) B038K1.full
    (insertPacket (P := Full) B038K2.full
    (insertPacket (P := Full) B038K3.full
    (insertPacket (P := Full) B038K4.full
    (insertPacket (P := Full) B038K5.full
    (insertPacket (P := Full) B038K6.full
    (insertPacket (P := Full) B038K7.full
    (show ∀ u ∈ ([] : List Packet), Full u from fun _ e => nomatch e)))))))))

noncomputable def blocks := inputs.map (fun u => u.parameters.b)

theorem ready (hc : ∀ X, Competitive X → Cover.Constraints X) : Ready blocks :=
  Fused.parts hc covered

theorem count :
    (ids B038K0.batches).length +
    (ids B038K1.batches).length +
    (ids B038K2.batches).length +
    (ids B038K3.batches).length +
    (ids B038K4.batches).length +
    (ids B038K5.batches).length +
    (ids B038K6.batches).length +
    (ids B038K7.batches).length = 29565 := by
  rw [B038K0.count, B038K1.count, B038K2.count, B038K3.count, B038K4.count, B038K5.count, B038K6.count, B038K7.count]
#print axioms count
#print axioms ready
end Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Part038
