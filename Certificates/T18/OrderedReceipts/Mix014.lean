import T18.OrderedFusedSound
import T18.OrderedJobs.B014K1.Result
import T18.OrderedJobs.B014K3.Result
import T18.OrderedJobs.B014K4.Result
import T18.OrderedJobs.B014K5.Result

/-! The complete blocks of part 014, whose other blocks carry earlier exclusions.
Every selector refers to the corresponding block of the existing graph census. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Mix014
open Queue
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 50000
noncomputable def inputs : List Packet := [B014K1.unit, B014K3.unit, B014K4.unit, B014K5.unit]
theorem covered : ∀ u ∈ inputs, Full u :=
  (insertPacket (P := Full) B014K1.full
    (insertPacket (P := Full) B014K3.full
    (insertPacket (P := Full) B014K4.full
    (insertPacket (P := Full) B014K5.full
    (show ∀ u ∈ ([] : List Packet), Full u from fun _ e => nomatch e)))))

noncomputable def blocks := inputs.map (fun u => u.parameters.b)

theorem ready (hc : ∀ X, Competitive X → Cover.Constraints X) : Ready blocks :=
  Fused.parts hc covered

theorem count :
    (ids B014K1.batches).length +
    (ids B014K3.batches).length +
    (ids B014K4.batches).length +
    (ids B014K5.batches).length = 15265 := by
  rw [B014K1.count, B014K3.count, B014K4.count, B014K5.count]
#print axioms count
#print axioms ready
end Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Mix014
