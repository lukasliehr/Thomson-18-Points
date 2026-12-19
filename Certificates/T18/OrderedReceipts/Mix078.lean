import T18.OrderedFusedSound
import T18.OrderedJobs.B078K0.Result
import T18.OrderedJobs.B078K1.Result
import T18.OrderedJobs.B078K2.Result
import T18.OrderedJobs.B078K3.Result
import T18.OrderedJobs.B078K5.Result
import T18.OrderedJobs.B078K7.Result

/-! The complete blocks of part 078, whose other blocks carry earlier exclusions.
Every selector refers to the corresponding block of the existing graph census. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Mix078
open Queue
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 50000
noncomputable def inputs : List Packet := [B078K0.unit, B078K1.unit, B078K2.unit, B078K3.unit, B078K5.unit, B078K7.unit]
theorem covered : ∀ u ∈ inputs, Full u :=
  (insertPacket (P := Full) B078K0.full
    (insertPacket (P := Full) B078K1.full
    (insertPacket (P := Full) B078K2.full
    (insertPacket (P := Full) B078K3.full
    (insertPacket (P := Full) B078K5.full
    (insertPacket (P := Full) B078K7.full
    (show ∀ u ∈ ([] : List Packet), Full u from fun _ e => nomatch e)))))))

noncomputable def blocks := inputs.map (fun u => u.parameters.b)

theorem ready (hc : ∀ X, Competitive X → Cover.Constraints X) : Ready blocks :=
  Fused.parts hc covered

theorem count :
    (ids B078K0.batches).length +
    (ids B078K1.batches).length +
    (ids B078K2.batches).length +
    (ids B078K3.batches).length +
    (ids B078K5.batches).length +
    (ids B078K7.batches).length = 21156 := by
  rw [B078K0.count, B078K1.count, B078K2.count, B078K3.count, B078K5.count, B078K7.count]
#print axioms count
#print axioms ready
end Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Mix078
