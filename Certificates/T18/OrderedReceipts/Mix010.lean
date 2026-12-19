import T18.OrderedFusedSound
import T18.OrderedJobs.B010K0.Result
import T18.OrderedJobs.B010K2.Result
import T18.OrderedJobs.B010K3.Result
import T18.OrderedJobs.B010K5.Result
import T18.OrderedJobs.B010K7.Result

/-! The complete blocks of part 010, whose other blocks carry earlier exclusions.
Every selector refers to the corresponding block of the existing graph census. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Mix010
open Queue
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 50000
noncomputable def inputs : List Packet := [B010K0.unit, B010K2.unit, B010K3.unit, B010K5.unit, B010K7.unit]
theorem covered : ∀ u ∈ inputs, Full u :=
  (insertPacket (P := Full) B010K0.full
    (insertPacket (P := Full) B010K2.full
    (insertPacket (P := Full) B010K3.full
    (insertPacket (P := Full) B010K5.full
    (insertPacket (P := Full) B010K7.full
    (show ∀ u ∈ ([] : List Packet), Full u from fun _ e => nomatch e))))))

noncomputable def blocks := inputs.map (fun u => u.parameters.b)

theorem ready (hc : ∀ X, Competitive X → Cover.Constraints X) : Ready blocks :=
  Fused.parts hc covered

theorem count :
    (ids B010K0.batches).length +
    (ids B010K2.batches).length +
    (ids B010K3.batches).length +
    (ids B010K5.batches).length +
    (ids B010K7.batches).length = 18983 := by
  rw [B010K0.count, B010K2.count, B010K3.count, B010K5.count, B010K7.count]
#print axioms count
#print axioms ready
end Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Mix010
