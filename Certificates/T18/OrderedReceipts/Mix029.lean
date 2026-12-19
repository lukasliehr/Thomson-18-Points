import T18.OrderedFusedSound
import T18.OrderedJobs.B029K2.Result
import T18.OrderedJobs.B029K3.Result
import T18.OrderedJobs.B029K4.Result
import T18.OrderedJobs.B029K5.Result
import T18.OrderedJobs.B029K6.Result
import T18.OrderedJobs.B029K7.Result

/-! The complete blocks of part 029, whose other blocks carry earlier exclusions.
Every selector refers to the corresponding block of the existing graph census. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Mix029
open Queue
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 50000
noncomputable def inputs : List Packet := [B029K2.unit, B029K3.unit, B029K4.unit, B029K5.unit, B029K6.unit, B029K7.unit]
theorem covered : ∀ u ∈ inputs, Full u :=
  (insertPacket (P := Full) B029K2.full
    (insertPacket (P := Full) B029K3.full
    (insertPacket (P := Full) B029K4.full
    (insertPacket (P := Full) B029K5.full
    (insertPacket (P := Full) B029K6.full
    (insertPacket (P := Full) B029K7.full
    (show ∀ u ∈ ([] : List Packet), Full u from fun _ e => nomatch e)))))))

noncomputable def blocks := inputs.map (fun u => u.parameters.b)

theorem ready (hc : ∀ X, Competitive X → Cover.Constraints X) : Ready blocks :=
  Fused.parts hc covered

theorem count :
    (ids B029K2.batches).length +
    (ids B029K3.batches).length +
    (ids B029K4.batches).length +
    (ids B029K5.batches).length +
    (ids B029K6.batches).length +
    (ids B029K7.batches).length = 21846 := by
  rw [B029K2.count, B029K3.count, B029K4.count, B029K5.count, B029K6.count, B029K7.count]
#print axioms count
#print axioms ready
end Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Mix029
