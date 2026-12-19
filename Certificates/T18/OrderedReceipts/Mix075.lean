import T18.OrderedFusedSound
import T18.OrderedJobs.B075K0.Result
import T18.OrderedJobs.B075K1.Result
import T18.OrderedJobs.B075K2.Result
import T18.OrderedJobs.B075K3.Result
import T18.OrderedJobs.B075K6.Result

/-! The complete blocks of part 075, whose other blocks carry earlier exclusions.
Every selector refers to the corresponding block of the existing graph census. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Mix075
open Queue
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 50000
noncomputable def inputs : List Packet := [B075K0.unit, B075K1.unit, B075K2.unit, B075K3.unit, B075K6.unit]
theorem covered : ∀ u ∈ inputs, Full u :=
  (insertPacket (P := Full) B075K0.full
    (insertPacket (P := Full) B075K1.full
    (insertPacket (P := Full) B075K2.full
    (insertPacket (P := Full) B075K3.full
    (insertPacket (P := Full) B075K6.full
    (show ∀ u ∈ ([] : List Packet), Full u from fun _ e => nomatch e))))))

noncomputable def blocks := inputs.map (fun u => u.parameters.b)

theorem ready (hc : ∀ X, Competitive X → Cover.Constraints X) : Ready blocks :=
  Fused.parts hc covered

theorem count :
    (ids B075K0.batches).length +
    (ids B075K1.batches).length +
    (ids B075K2.batches).length +
    (ids B075K3.batches).length +
    (ids B075K6.batches).length = 18366 := by
  rw [B075K0.count, B075K1.count, B075K2.count, B075K3.count, B075K6.count]
#print axioms count
#print axioms ready
end Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Mix075
