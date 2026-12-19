import T18.OrderedFusedSound
import T18.OrderedJobs.B007K2.Result
import T18.OrderedJobs.B007K3.Result
import T18.OrderedJobs.B007K4.Result
import T18.OrderedJobs.B007K5.Result
import T18.OrderedJobs.B007K6.Result

/-! The complete blocks of part 007, whose other blocks carry earlier exclusions.
Every selector refers to the corresponding block of the existing graph census. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Mix007
open Queue
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 50000
noncomputable def inputs : List Packet := [B007K2.unit, B007K3.unit, B007K4.unit, B007K5.unit, B007K6.unit]
theorem covered : ∀ u ∈ inputs, Full u :=
  (insertPacket (P := Full) B007K2.full
    (insertPacket (P := Full) B007K3.full
    (insertPacket (P := Full) B007K4.full
    (insertPacket (P := Full) B007K5.full
    (insertPacket (P := Full) B007K6.full
    (show ∀ u ∈ ([] : List Packet), Full u from fun _ e => nomatch e))))))

noncomputable def blocks := inputs.map (fun u => u.parameters.b)

theorem ready (hc : ∀ X, Competitive X → Cover.Constraints X) : Ready blocks :=
  Fused.parts hc covered

theorem count :
    (ids B007K2.batches).length +
    (ids B007K3.batches).length +
    (ids B007K4.batches).length +
    (ids B007K5.batches).length +
    (ids B007K6.batches).length = 19171 := by
  rw [B007K2.count, B007K3.count, B007K4.count, B007K5.count, B007K6.count]
#print axioms count
#print axioms ready
end Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Mix007
