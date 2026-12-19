import T18.OrderedFusedSound
import T18.OrderedJobs.B053K0.Result
import T18.OrderedJobs.B053K2.Result
import T18.OrderedJobs.B053K3.Result
import T18.OrderedJobs.B053K4.Result
import T18.OrderedJobs.B053K5.Result
import T18.OrderedJobs.B053K6.Result

/-! The complete blocks of part 053, whose other blocks carry earlier exclusions.
Every selector refers to the corresponding block of the existing graph census. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Mix053
open Queue
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 50000
noncomputable def inputs : List Packet := [B053K0.unit, B053K2.unit, B053K3.unit, B053K4.unit, B053K5.unit, B053K6.unit]
theorem covered : ∀ u ∈ inputs, Full u :=
  (insertPacket (P := Full) B053K0.full
    (insertPacket (P := Full) B053K2.full
    (insertPacket (P := Full) B053K3.full
    (insertPacket (P := Full) B053K4.full
    (insertPacket (P := Full) B053K5.full
    (insertPacket (P := Full) B053K6.full
    (show ∀ u ∈ ([] : List Packet), Full u from fun _ e => nomatch e)))))))

noncomputable def blocks := inputs.map (fun u => u.parameters.b)

theorem ready (hc : ∀ X, Competitive X → Cover.Constraints X) : Ready blocks :=
  Fused.parts hc covered

theorem count :
    (ids B053K0.batches).length +
    (ids B053K2.batches).length +
    (ids B053K3.batches).length +
    (ids B053K4.batches).length +
    (ids B053K5.batches).length +
    (ids B053K6.batches).length = 22665 := by
  rw [B053K0.count, B053K2.count, B053K3.count, B053K4.count, B053K5.count, B053K6.count]
#print axioms count
#print axioms ready
end Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Mix053
