import T18.OrderedFusedSound
import T18.OrderedJobs.B043K1.Result
import T18.OrderedJobs.B043K2.Result
import T18.OrderedJobs.B043K3.Result
import T18.OrderedJobs.B043K4.Result
import T18.OrderedJobs.B043K5.Result
import T18.OrderedJobs.B043K6.Result
import T18.OrderedJobs.B043K7.Result

/-! The complete blocks of part 043, whose other blocks carry earlier exclusions.
Every selector refers to the corresponding block of the existing graph census. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Mix043
open Queue
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 50000
noncomputable def inputs : List Packet := [B043K1.unit, B043K2.unit, B043K3.unit, B043K4.unit, B043K5.unit, B043K6.unit, B043K7.unit]
theorem covered : ∀ u ∈ inputs, Full u :=
  (insertPacket (P := Full) B043K1.full
    (insertPacket (P := Full) B043K2.full
    (insertPacket (P := Full) B043K3.full
    (insertPacket (P := Full) B043K4.full
    (insertPacket (P := Full) B043K5.full
    (insertPacket (P := Full) B043K6.full
    (insertPacket (P := Full) B043K7.full
    (show ∀ u ∈ ([] : List Packet), Full u from fun _ e => nomatch e))))))))

noncomputable def blocks := inputs.map (fun u => u.parameters.b)

theorem ready (hc : ∀ X, Competitive X → Cover.Constraints X) : Ready blocks :=
  Fused.parts hc covered

theorem count :
    (ids B043K1.batches).length +
    (ids B043K2.batches).length +
    (ids B043K3.batches).length +
    (ids B043K4.batches).length +
    (ids B043K5.batches).length +
    (ids B043K6.batches).length +
    (ids B043K7.batches).length = 26069 := by
  rw [B043K1.count, B043K2.count, B043K3.count, B043K4.count, B043K5.count, B043K6.count, B043K7.count]
#print axioms count
#print axioms ready
end Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Mix043
