import T18.OrderedFusedSound
import T18.OrderedJobs.B045K1.Result
import T18.OrderedJobs.B045K2.Result
import T18.OrderedJobs.B045K4.Result
import T18.OrderedJobs.B045K5.Result
import T18.OrderedJobs.B045K7.Result

/-! The complete blocks of part 045, whose other blocks carry earlier exclusions.
Every selector refers to the corresponding block of the existing graph census. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Mix045
open Queue
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 50000
noncomputable def inputs : List Packet := [B045K1.unit, B045K2.unit, B045K4.unit, B045K5.unit, B045K7.unit]
theorem covered : ∀ u ∈ inputs, Full u :=
  (insertPacket (P := Full) B045K1.full
    (insertPacket (P := Full) B045K2.full
    (insertPacket (P := Full) B045K4.full
    (insertPacket (P := Full) B045K5.full
    (insertPacket (P := Full) B045K7.full
    (show ∀ u ∈ ([] : List Packet), Full u from fun _ e => nomatch e))))))

noncomputable def blocks := inputs.map (fun u => u.parameters.b)

theorem ready (hc : ∀ X, Competitive X → Cover.Constraints X) : Ready blocks :=
  Fused.parts hc covered

theorem count :
    (ids B045K1.batches).length +
    (ids B045K2.batches).length +
    (ids B045K4.batches).length +
    (ids B045K5.batches).length +
    (ids B045K7.batches).length = 18711 := by
  rw [B045K1.count, B045K2.count, B045K4.count, B045K5.count, B045K7.count]
#print axioms count
#print axioms ready
end Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Mix045
