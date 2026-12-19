import T18.OrderedFusedSound
import T18.OrderedJobs.B015K0.Result
import T18.OrderedJobs.B015K1.Result
import T18.OrderedJobs.B015K2.Result
import T18.OrderedJobs.B015K6.Result

/-! The complete blocks of part 015, whose other blocks carry earlier exclusions.
Every selector refers to the corresponding block of the existing graph census. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Mix015
open Queue
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 50000
noncomputable def inputs : List Packet := [B015K0.unit, B015K1.unit, B015K2.unit, B015K6.unit]
theorem covered : ∀ u ∈ inputs, Full u :=
  (insertPacket (P := Full) B015K0.full
    (insertPacket (P := Full) B015K1.full
    (insertPacket (P := Full) B015K2.full
    (insertPacket (P := Full) B015K6.full
    (show ∀ u ∈ ([] : List Packet), Full u from fun _ e => nomatch e)))))

noncomputable def blocks := inputs.map (fun u => u.parameters.b)

theorem ready (hc : ∀ X, Competitive X → Cover.Constraints X) : Ready blocks :=
  Fused.parts hc covered

theorem count :
    (ids B015K0.batches).length +
    (ids B015K1.batches).length +
    (ids B015K2.batches).length +
    (ids B015K6.batches).length = 15296 := by
  rw [B015K0.count, B015K1.count, B015K2.count, B015K6.count]
#print axioms count
#print axioms ready
end Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Mix015
