import T18.OrderedFusedSound
import T18.OrderedJobs.B009K0.Result
import T18.OrderedJobs.B009K1.Result
import T18.OrderedJobs.B009K2.Result
import T18.OrderedJobs.B009K5.Result
import T18.OrderedJobs.B009K6.Result
import T18.OrderedJobs.B009K7.Result

/-! The complete blocks of part 009, whose other blocks carry earlier exclusions.
Every selector refers to the corresponding block of the existing graph census. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Mix009
open Queue
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 50000
noncomputable def inputs : List Packet := [B009K0.unit, B009K1.unit, B009K2.unit, B009K5.unit, B009K6.unit, B009K7.unit]
theorem covered : ∀ u ∈ inputs, Full u :=
  (insertPacket (P := Full) B009K0.full
    (insertPacket (P := Full) B009K1.full
    (insertPacket (P := Full) B009K2.full
    (insertPacket (P := Full) B009K5.full
    (insertPacket (P := Full) B009K6.full
    (insertPacket (P := Full) B009K7.full
    (show ∀ u ∈ ([] : List Packet), Full u from fun _ e => nomatch e)))))))

noncomputable def blocks := inputs.map (fun u => u.parameters.b)

theorem ready (hc : ∀ X, Competitive X → Cover.Constraints X) : Ready blocks :=
  Fused.parts hc covered

theorem count :
    (ids B009K0.batches).length +
    (ids B009K1.batches).length +
    (ids B009K2.batches).length +
    (ids B009K5.batches).length +
    (ids B009K6.batches).length +
    (ids B009K7.batches).length = 22605 := by
  rw [B009K0.count, B009K1.count, B009K2.count, B009K5.count, B009K6.count, B009K7.count]
#print axioms count
#print axioms ready
end Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Mix009
