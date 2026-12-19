import T18.OrderedFusedSound
import T18.OrderedJobs.B052K0.Result
import T18.OrderedJobs.B052K2.Result
import T18.OrderedJobs.B052K3.Result
import T18.OrderedJobs.B052K4.Result
import T18.OrderedJobs.B052K6.Result

/-! The complete blocks of part 052, whose other blocks carry earlier exclusions.
Every selector refers to the corresponding block of the existing graph census. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Mix052
open Queue
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 50000
noncomputable def inputs : List Packet := [B052K0.unit, B052K2.unit, B052K3.unit, B052K4.unit, B052K6.unit]
theorem covered : ∀ u ∈ inputs, Full u :=
  (insertPacket (P := Full) B052K0.full
    (insertPacket (P := Full) B052K2.full
    (insertPacket (P := Full) B052K3.full
    (insertPacket (P := Full) B052K4.full
    (insertPacket (P := Full) B052K6.full
    (show ∀ u ∈ ([] : List Packet), Full u from fun _ e => nomatch e))))))

noncomputable def blocks := inputs.map (fun u => u.parameters.b)

theorem ready (hc : ∀ X, Competitive X → Cover.Constraints X) : Ready blocks :=
  Fused.parts hc covered

theorem count :
    (ids B052K0.batches).length +
    (ids B052K2.batches).length +
    (ids B052K3.batches).length +
    (ids B052K4.batches).length +
    (ids B052K6.batches).length = 18571 := by
  rw [B052K0.count, B052K2.count, B052K3.count, B052K4.count, B052K6.count]
#print axioms count
#print axioms ready
end Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Mix052
