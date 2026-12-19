import T18.OrderedFusedSound
import T18.OrderedJobs.B042K0.Result
import T18.OrderedJobs.B042K2.Result
import T18.OrderedJobs.B042K3.Result
import T18.OrderedJobs.B042K4.Result
import T18.OrderedJobs.B042K5.Result
import T18.OrderedJobs.B042K6.Result
import T18.OrderedJobs.B042K7.Result

/-! The complete blocks of part 042, whose other blocks carry earlier exclusions.
Every selector refers to the corresponding block of the existing graph census. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Mix042
open Queue
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 50000
noncomputable def inputs : List Packet := [B042K0.unit, B042K2.unit, B042K3.unit, B042K4.unit, B042K5.unit, B042K6.unit, B042K7.unit]
theorem covered : ∀ u ∈ inputs, Full u :=
  (insertPacket (P := Full) B042K0.full
    (insertPacket (P := Full) B042K2.full
    (insertPacket (P := Full) B042K3.full
    (insertPacket (P := Full) B042K4.full
    (insertPacket (P := Full) B042K5.full
    (insertPacket (P := Full) B042K6.full
    (insertPacket (P := Full) B042K7.full
    (show ∀ u ∈ ([] : List Packet), Full u from fun _ e => nomatch e))))))))

noncomputable def blocks := inputs.map (fun u => u.parameters.b)

theorem ready (hc : ∀ X, Competitive X → Cover.Constraints X) : Ready blocks :=
  Fused.parts hc covered

theorem count :
    (ids B042K0.batches).length +
    (ids B042K2.batches).length +
    (ids B042K3.batches).length +
    (ids B042K4.batches).length +
    (ids B042K5.batches).length +
    (ids B042K6.batches).length +
    (ids B042K7.batches).length = 25736 := by
  rw [B042K0.count, B042K2.count, B042K3.count, B042K4.count, B042K5.count, B042K6.count, B042K7.count]
#print axioms count
#print axioms ready
end Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Mix042
