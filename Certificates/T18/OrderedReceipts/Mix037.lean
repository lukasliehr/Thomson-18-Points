import T18.OrderedFusedSound
import T18.OrderedJobs.B037K0.Result
import T18.OrderedJobs.B037K2.Result
import T18.OrderedJobs.B037K3.Result
import T18.OrderedJobs.B037K4.Result
import T18.OrderedJobs.B037K5.Result
import T18.OrderedJobs.B037K6.Result
import T18.OrderedJobs.B037K7.Result

/-! The complete blocks of part 037, whose other blocks carry earlier exclusions.
Every selector refers to the corresponding block of the existing graph census. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Mix037
open Queue
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 50000
noncomputable def inputs : List Packet := [B037K0.unit, B037K2.unit, B037K3.unit, B037K4.unit, B037K5.unit, B037K6.unit, B037K7.unit]
theorem covered : ∀ u ∈ inputs, Full u :=
  (insertPacket (P := Full) B037K0.full
    (insertPacket (P := Full) B037K2.full
    (insertPacket (P := Full) B037K3.full
    (insertPacket (P := Full) B037K4.full
    (insertPacket (P := Full) B037K5.full
    (insertPacket (P := Full) B037K6.full
    (insertPacket (P := Full) B037K7.full
    (show ∀ u ∈ ([] : List Packet), Full u from fun _ e => nomatch e))))))))

noncomputable def blocks := inputs.map (fun u => u.parameters.b)

theorem ready (hc : ∀ X, Competitive X → Cover.Constraints X) : Ready blocks :=
  Fused.parts hc covered

theorem count :
    (ids B037K0.batches).length +
    (ids B037K2.batches).length +
    (ids B037K3.batches).length +
    (ids B037K4.batches).length +
    (ids B037K5.batches).length +
    (ids B037K6.batches).length +
    (ids B037K7.batches).length = 26190 := by
  rw [B037K0.count, B037K2.count, B037K3.count, B037K4.count, B037K5.count, B037K6.count, B037K7.count]
#print axioms count
#print axioms ready
end Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Mix037
