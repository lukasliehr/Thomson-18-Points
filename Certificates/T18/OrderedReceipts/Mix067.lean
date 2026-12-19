import T18.OrderedFusedSound
import T18.OrderedJobs.B067K0.Result
import T18.OrderedJobs.B067K1.Result
import T18.OrderedJobs.B067K4.Result
import T18.OrderedJobs.B067K5.Result
import T18.OrderedJobs.B067K6.Result

/-! The complete blocks of part 067, whose other blocks carry earlier exclusions.
Every selector refers to the corresponding block of the existing graph census. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Mix067
open Queue
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 50000
noncomputable def inputs : List Packet := [B067K0.unit, B067K1.unit, B067K4.unit, B067K5.unit, B067K6.unit]
theorem covered : ∀ u ∈ inputs, Full u :=
  (insertPacket (P := Full) B067K0.full
    (insertPacket (P := Full) B067K1.full
    (insertPacket (P := Full) B067K4.full
    (insertPacket (P := Full) B067K5.full
    (insertPacket (P := Full) B067K6.full
    (show ∀ u ∈ ([] : List Packet), Full u from fun _ e => nomatch e))))))

noncomputable def blocks := inputs.map (fun u => u.parameters.b)

theorem ready (hc : ∀ X, Competitive X → Cover.Constraints X) : Ready blocks :=
  Fused.parts hc covered

theorem count :
    (ids B067K0.batches).length +
    (ids B067K1.batches).length +
    (ids B067K4.batches).length +
    (ids B067K5.batches).length +
    (ids B067K6.batches).length = 17914 := by
  rw [B067K0.count, B067K1.count, B067K4.count, B067K5.count, B067K6.count]
#print axioms count
#print axioms ready
end Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Mix067
