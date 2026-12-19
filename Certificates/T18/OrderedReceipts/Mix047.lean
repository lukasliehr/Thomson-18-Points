import T18.OrderedFusedSound
import T18.OrderedJobs.B047K0.Result
import T18.OrderedJobs.B047K1.Result
import T18.OrderedJobs.B047K2.Result
import T18.OrderedJobs.B047K3.Result
import T18.OrderedJobs.B047K4.Result
import T18.OrderedJobs.B047K5.Result
import T18.OrderedJobs.B047K7.Result

/-! The complete blocks of part 047, whose other blocks carry earlier exclusions.
Every selector refers to the corresponding block of the existing graph census. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Mix047
open Queue
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 50000
noncomputable def inputs : List Packet := [B047K0.unit, B047K1.unit, B047K2.unit, B047K3.unit, B047K4.unit, B047K5.unit, B047K7.unit]
theorem covered : ∀ u ∈ inputs, Full u :=
  (insertPacket (P := Full) B047K0.full
    (insertPacket (P := Full) B047K1.full
    (insertPacket (P := Full) B047K2.full
    (insertPacket (P := Full) B047K3.full
    (insertPacket (P := Full) B047K4.full
    (insertPacket (P := Full) B047K5.full
    (insertPacket (P := Full) B047K7.full
    (show ∀ u ∈ ([] : List Packet), Full u from fun _ e => nomatch e))))))))

noncomputable def blocks := inputs.map (fun u => u.parameters.b)

theorem ready (hc : ∀ X, Competitive X → Cover.Constraints X) : Ready blocks :=
  Fused.parts hc covered

theorem count :
    (ids B047K0.batches).length +
    (ids B047K1.batches).length +
    (ids B047K2.batches).length +
    (ids B047K3.batches).length +
    (ids B047K4.batches).length +
    (ids B047K5.batches).length +
    (ids B047K7.batches).length = 25271 := by
  rw [B047K0.count, B047K1.count, B047K2.count, B047K3.count, B047K4.count, B047K5.count, B047K7.count]
#print axioms count
#print axioms ready
end Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Mix047
