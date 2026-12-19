import T18.OrderedFusedSound
import T18.OrderedJobs.B026K1.Result
import T18.OrderedJobs.B026K2.Result
import T18.OrderedJobs.B026K3.Result
import T18.OrderedJobs.B026K5.Result

/-! The complete blocks of part 026, whose other blocks carry earlier exclusions.
Every selector refers to the corresponding block of the existing graph census. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Mix026
open Queue
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 50000
noncomputable def inputs : List Packet := [B026K1.unit, B026K2.unit, B026K3.unit, B026K5.unit]
theorem covered : ∀ u ∈ inputs, Full u :=
  (insertPacket (P := Full) B026K1.full
    (insertPacket (P := Full) B026K2.full
    (insertPacket (P := Full) B026K3.full
    (insertPacket (P := Full) B026K5.full
    (show ∀ u ∈ ([] : List Packet), Full u from fun _ e => nomatch e)))))

noncomputable def blocks := inputs.map (fun u => u.parameters.b)

theorem ready (hc : ∀ X, Competitive X → Cover.Constraints X) : Ready blocks :=
  Fused.parts hc covered

theorem count :
    (ids B026K1.batches).length +
    (ids B026K2.batches).length +
    (ids B026K3.batches).length +
    (ids B026K5.batches).length = 14989 := by
  rw [B026K1.count, B026K2.count, B026K3.count, B026K5.count]
#print axioms count
#print axioms ready
end Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Mix026
