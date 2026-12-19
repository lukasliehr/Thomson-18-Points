import T18.OrderedFusedSound
import T18.OrderedJobs.B076K0.Result
import T18.OrderedJobs.B076K1.Result
import T18.OrderedJobs.B076K2.Result
import T18.OrderedJobs.B076K3.Result
import T18.OrderedJobs.B076K4.Result
import T18.OrderedJobs.B076K5.Result

/-! The complete blocks of part 076, whose other blocks carry earlier exclusions.
Every selector refers to the corresponding block of the existing graph census. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Mix076
open Queue
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 50000
noncomputable def inputs : List Packet := [B076K0.unit, B076K1.unit, B076K2.unit, B076K3.unit, B076K4.unit, B076K5.unit]
theorem covered : ∀ u ∈ inputs, Full u :=
  (insertPacket (P := Full) B076K0.full
    (insertPacket (P := Full) B076K1.full
    (insertPacket (P := Full) B076K2.full
    (insertPacket (P := Full) B076K3.full
    (insertPacket (P := Full) B076K4.full
    (insertPacket (P := Full) B076K5.full
    (show ∀ u ∈ ([] : List Packet), Full u from fun _ e => nomatch e)))))))

noncomputable def blocks := inputs.map (fun u => u.parameters.b)

theorem ready (hc : ∀ X, Competitive X → Cover.Constraints X) : Ready blocks :=
  Fused.parts hc covered

theorem count :
    (ids B076K0.batches).length +
    (ids B076K1.batches).length +
    (ids B076K2.batches).length +
    (ids B076K3.batches).length +
    (ids B076K4.batches).length +
    (ids B076K5.batches).length = 21645 := by
  rw [B076K0.count, B076K1.count, B076K2.count, B076K3.count, B076K4.count, B076K5.count]
#print axioms count
#print axioms ready
end Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Mix076
