import T18.OrderedFusedSound
import T18.OrderedJobs.B082K0.Result
import T18.OrderedJobs.B082K2.Result
import T18.OrderedJobs.B082K4.Result
import T18.OrderedJobs.B082K5.Result
import T18.OrderedJobs.B082K6.Result
import T18.OrderedJobs.B082K7.Result

/-! The complete blocks of part 082, whose other blocks carry earlier exclusions.
Every selector refers to the corresponding block of the existing graph census. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Mix082
open Queue
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 50000
noncomputable def inputs : List Packet := [B082K0.unit, B082K2.unit, B082K4.unit, B082K5.unit, B082K6.unit, B082K7.unit]
theorem covered : ∀ u ∈ inputs, Full u :=
  (insertPacket (P := Full) B082K0.full
    (insertPacket (P := Full) B082K2.full
    (insertPacket (P := Full) B082K4.full
    (insertPacket (P := Full) B082K5.full
    (insertPacket (P := Full) B082K6.full
    (insertPacket (P := Full) B082K7.full
    (show ∀ u ∈ ([] : List Packet), Full u from fun _ e => nomatch e)))))))

noncomputable def blocks := inputs.map (fun u => u.parameters.b)

theorem ready (hc : ∀ X, Competitive X → Cover.Constraints X) : Ready blocks :=
  Fused.parts hc covered

theorem count :
    (ids B082K0.batches).length +
    (ids B082K2.batches).length +
    (ids B082K4.batches).length +
    (ids B082K5.batches).length +
    (ids B082K6.batches).length +
    (ids B082K7.batches).length = 21387 := by
  rw [B082K0.count, B082K2.count, B082K4.count, B082K5.count, B082K6.count, B082K7.count]
#print axioms count
#print axioms ready
end Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Mix082
