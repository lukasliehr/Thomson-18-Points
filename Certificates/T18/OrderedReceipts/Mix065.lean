import T18.OrderedFusedSound
import T18.OrderedJobs.B065K0.Result
import T18.OrderedJobs.B065K1.Result
import T18.OrderedJobs.B065K2.Result
import T18.OrderedJobs.B065K4.Result
import T18.OrderedJobs.B065K5.Result
import T18.OrderedJobs.B065K7.Result

/-! The complete blocks of part 065, whose other blocks carry earlier exclusions.
Every selector refers to the corresponding block of the existing graph census. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Mix065
open Queue
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 50000
noncomputable def inputs : List Packet := [B065K0.unit, B065K1.unit, B065K2.unit, B065K4.unit, B065K5.unit, B065K7.unit]
theorem covered : ∀ u ∈ inputs, Full u :=
  (insertPacket (P := Full) B065K0.full
    (insertPacket (P := Full) B065K1.full
    (insertPacket (P := Full) B065K2.full
    (insertPacket (P := Full) B065K4.full
    (insertPacket (P := Full) B065K5.full
    (insertPacket (P := Full) B065K7.full
    (show ∀ u ∈ ([] : List Packet), Full u from fun _ e => nomatch e)))))))

noncomputable def blocks := inputs.map (fun u => u.parameters.b)

theorem ready (hc : ∀ X, Competitive X → Cover.Constraints X) : Ready blocks :=
  Fused.parts hc covered

theorem count :
    (ids B065K0.batches).length +
    (ids B065K1.batches).length +
    (ids B065K2.batches).length +
    (ids B065K4.batches).length +
    (ids B065K5.batches).length +
    (ids B065K7.batches).length = 21103 := by
  rw [B065K0.count, B065K1.count, B065K2.count, B065K4.count, B065K5.count, B065K7.count]
#print axioms count
#print axioms ready
end Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Mix065
