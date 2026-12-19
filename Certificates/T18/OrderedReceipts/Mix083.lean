import T18.OrderedFusedSound
import T18.OrderedJobs.B083K1.Result
import T18.OrderedJobs.B083K4.Result
import T18.OrderedJobs.B083K5.Result
import T18.OrderedJobs.B083K6.Result
import T18.OrderedJobs.B083K7.Result

/-! The complete blocks of part 083, whose other blocks carry earlier exclusions.
Every selector refers to the corresponding block of the existing graph census. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Mix083
open Queue
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 50000
noncomputable def inputs : List Packet := [B083K1.unit, B083K4.unit, B083K5.unit, B083K6.unit, B083K7.unit]
theorem covered : ∀ u ∈ inputs, Full u :=
  (insertPacket (P := Full) B083K1.full
    (insertPacket (P := Full) B083K4.full
    (insertPacket (P := Full) B083K5.full
    (insertPacket (P := Full) B083K6.full
    (insertPacket (P := Full) B083K7.full
    (show ∀ u ∈ ([] : List Packet), Full u from fun _ e => nomatch e))))))

noncomputable def blocks := inputs.map (fun u => u.parameters.b)

theorem ready (hc : ∀ X, Competitive X → Cover.Constraints X) : Ready blocks :=
  Fused.parts hc covered

theorem count :
    (ids B083K1.batches).length +
    (ids B083K4.batches).length +
    (ids B083K5.batches).length +
    (ids B083K6.batches).length +
    (ids B083K7.batches).length = 17570 := by
  rw [B083K1.count, B083K4.count, B083K5.count, B083K6.count, B083K7.count]
#print axioms count
#print axioms ready
end Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Mix083
