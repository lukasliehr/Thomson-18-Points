import T18.OrderedFusedSound
import T18.OrderedJobs.B050K0.Result
import T18.OrderedJobs.B050K1.Result
import T18.OrderedJobs.B050K2.Result
import T18.OrderedJobs.B050K3.Result
import T18.OrderedJobs.B050K4.Result
import T18.OrderedJobs.B050K5.Result
import T18.OrderedJobs.B050K6.Result
import T18.OrderedJobs.B050K7.Result

/-! Complete original tag-ten coverage for part 050. Every selector refers to
the corresponding block of the existing graph census. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Part050
open Queue
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 50000
noncomputable def inputs : List Packet := [B050K0.unit, B050K1.unit, B050K2.unit, B050K3.unit, B050K4.unit, B050K5.unit, B050K6.unit, B050K7.unit]
theorem covered : ∀ u ∈ inputs, Full u :=
  (insertPacket (P := Full) B050K0.full
    (insertPacket (P := Full) B050K1.full
    (insertPacket (P := Full) B050K2.full
    (insertPacket (P := Full) B050K3.full
    (insertPacket (P := Full) B050K4.full
    (insertPacket (P := Full) B050K5.full
    (insertPacket (P := Full) B050K6.full
    (insertPacket (P := Full) B050K7.full
    (show ∀ u ∈ ([] : List Packet), Full u from fun _ e => nomatch e)))))))))

noncomputable def blocks := inputs.map (fun u => u.parameters.b)

theorem ready (hc : ∀ X, Competitive X → Cover.Constraints X) : Ready blocks :=
  Fused.parts hc covered

theorem count :
    (ids B050K0.batches).length +
    (ids B050K1.batches).length +
    (ids B050K2.batches).length +
    (ids B050K3.batches).length +
    (ids B050K4.batches).length +
    (ids B050K5.batches).length +
    (ids B050K6.batches).length +
    (ids B050K7.batches).length = 30044 := by
  rw [B050K0.count, B050K1.count, B050K2.count, B050K3.count, B050K4.count, B050K5.count, B050K6.count, B050K7.count]
#print axioms count
#print axioms ready
end Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Part050
