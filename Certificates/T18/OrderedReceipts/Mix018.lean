import T18.OrderedFusedSound
import T18.OrderedJobs.B018K2.Result
import T18.OrderedJobs.B018K4.Result
import T18.OrderedJobs.B018K5.Result
import T18.OrderedJobs.B018K6.Result

/-! The complete blocks of part 018, whose other blocks carry earlier exclusions.
Every selector refers to the corresponding block of the existing graph census. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Mix018
open Queue
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 50000
noncomputable def inputs : List Packet := [B018K2.unit, B018K4.unit, B018K5.unit, B018K6.unit]
theorem covered : ∀ u ∈ inputs, Full u :=
  (insertPacket (P := Full) B018K2.full
    (insertPacket (P := Full) B018K4.full
    (insertPacket (P := Full) B018K5.full
    (insertPacket (P := Full) B018K6.full
    (show ∀ u ∈ ([] : List Packet), Full u from fun _ e => nomatch e)))))

noncomputable def blocks := inputs.map (fun u => u.parameters.b)

theorem ready (hc : ∀ X, Competitive X → Cover.Constraints X) : Ready blocks :=
  Fused.parts hc covered

theorem count :
    (ids B018K2.batches).length +
    (ids B018K4.batches).length +
    (ids B018K5.batches).length +
    (ids B018K6.batches).length = 15365 := by
  rw [B018K2.count, B018K4.count, B018K5.count, B018K6.count]
#print axioms count
#print axioms ready
end Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Mix018
