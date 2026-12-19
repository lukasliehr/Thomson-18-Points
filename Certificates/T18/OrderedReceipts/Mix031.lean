import T18.OrderedFusedSound
import T18.OrderedJobs.B031K2.Result
import T18.OrderedJobs.B031K5.Result
import T18.OrderedJobs.B031K6.Result
import T18.OrderedJobs.B031K7.Result

/-! The complete blocks of part 031, whose other blocks carry earlier exclusions.
Every selector refers to the corresponding block of the existing graph census. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Mix031
open Queue
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 50000
noncomputable def inputs : List Packet := [B031K2.unit, B031K5.unit, B031K6.unit, B031K7.unit]
theorem covered : ∀ u ∈ inputs, Full u :=
  (insertPacket (P := Full) B031K2.full
    (insertPacket (P := Full) B031K5.full
    (insertPacket (P := Full) B031K6.full
    (insertPacket (P := Full) B031K7.full
    (show ∀ u ∈ ([] : List Packet), Full u from fun _ e => nomatch e)))))

noncomputable def blocks := inputs.map (fun u => u.parameters.b)

theorem ready (hc : ∀ X, Competitive X → Cover.Constraints X) : Ready blocks :=
  Fused.parts hc covered

theorem count :
    (ids B031K2.batches).length +
    (ids B031K5.batches).length +
    (ids B031K6.batches).length +
    (ids B031K7.batches).length = 14296 := by
  rw [B031K2.count, B031K5.count, B031K6.count, B031K7.count]
#print axioms count
#print axioms ready
end Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Mix031
