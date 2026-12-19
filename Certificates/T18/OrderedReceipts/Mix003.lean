import T18.OrderedFusedSound
import T18.OrderedJobs.B003K1.Result
import T18.OrderedJobs.B003K2.Result
import T18.OrderedJobs.B003K3.Result
import T18.OrderedJobs.B003K4.Result
import T18.OrderedJobs.B003K5.Result
import T18.OrderedJobs.B003K6.Result
import T18.OrderedJobs.B003K7.Result

/-! The complete blocks of part 003, whose other blocks carry earlier exclusions.
Every selector refers to the corresponding block of the existing graph census. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Mix003
open Queue
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 50000
noncomputable def inputs : List Packet := [B003K1.unit, B003K2.unit, B003K3.unit, B003K4.unit, B003K5.unit, B003K6.unit, B003K7.unit]
theorem covered : ∀ u ∈ inputs, Full u :=
  (insertPacket (P := Full) B003K1.full
    (insertPacket (P := Full) B003K2.full
    (insertPacket (P := Full) B003K3.full
    (insertPacket (P := Full) B003K4.full
    (insertPacket (P := Full) B003K5.full
    (insertPacket (P := Full) B003K6.full
    (insertPacket (P := Full) B003K7.full
    (show ∀ u ∈ ([] : List Packet), Full u from fun _ e => nomatch e))))))))

noncomputable def blocks := inputs.map (fun u => u.parameters.b)

theorem ready (hc : ∀ X, Competitive X → Cover.Constraints X) : Ready blocks :=
  Fused.parts hc covered

theorem count :
    (ids B003K1.batches).length +
    (ids B003K2.batches).length +
    (ids B003K3.batches).length +
    (ids B003K4.batches).length +
    (ids B003K5.batches).length +
    (ids B003K6.batches).length +
    (ids B003K7.batches).length = 27532 := by
  rw [B003K1.count, B003K2.count, B003K3.count, B003K4.count, B003K5.count, B003K6.count, B003K7.count]
#print axioms count
#print axioms ready
end Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Mix003
