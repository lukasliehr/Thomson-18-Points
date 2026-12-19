import T18.OrderedFusedSound
import T18.OrderedJobs.B019K0.Result
import T18.OrderedJobs.B019K1.Result
import T18.OrderedJobs.B019K2.Result
import T18.OrderedJobs.B019K4.Result
import T18.OrderedJobs.B019K5.Result
import T18.OrderedJobs.B019K7.Result

/-! The complete blocks of part 019, whose other blocks carry earlier exclusions.
Every selector refers to the corresponding block of the existing graph census. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Mix019
open Queue
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 50000
noncomputable def inputs : List Packet := [B019K0.unit, B019K1.unit, B019K2.unit, B019K4.unit, B019K5.unit, B019K7.unit]
theorem covered : ∀ u ∈ inputs, Full u :=
  (insertPacket (P := Full) B019K0.full
    (insertPacket (P := Full) B019K1.full
    (insertPacket (P := Full) B019K2.full
    (insertPacket (P := Full) B019K4.full
    (insertPacket (P := Full) B019K5.full
    (insertPacket (P := Full) B019K7.full
    (show ∀ u ∈ ([] : List Packet), Full u from fun _ e => nomatch e)))))))

noncomputable def blocks := inputs.map (fun u => u.parameters.b)

theorem ready (hc : ∀ X, Competitive X → Cover.Constraints X) : Ready blocks :=
  Fused.parts hc covered

theorem count :
    (ids B019K0.batches).length +
    (ids B019K1.batches).length +
    (ids B019K2.batches).length +
    (ids B019K4.batches).length +
    (ids B019K5.batches).length +
    (ids B019K7.batches).length = 22880 := by
  rw [B019K0.count, B019K1.count, B019K2.count, B019K4.count, B019K5.count, B019K7.count]
#print axioms count
#print axioms ready
end Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Mix019
