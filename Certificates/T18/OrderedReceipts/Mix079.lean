import T18.OrderedFusedSound
import T18.OrderedJobs.B079K1.Result
import T18.OrderedJobs.B079K2.Result
import T18.OrderedJobs.B079K3.Result
import T18.OrderedJobs.B079K4.Result
import T18.OrderedJobs.B079K5.Result
import T18.OrderedJobs.B079K7.Result

/-! The complete blocks of part 079, whose other blocks carry earlier exclusions.
Every selector refers to the corresponding block of the existing graph census. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Mix079
open Queue
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 50000
noncomputable def inputs : List Packet := [B079K1.unit, B079K2.unit, B079K3.unit, B079K4.unit, B079K5.unit, B079K7.unit]
theorem covered : ∀ u ∈ inputs, Full u :=
  (insertPacket (P := Full) B079K1.full
    (insertPacket (P := Full) B079K2.full
    (insertPacket (P := Full) B079K3.full
    (insertPacket (P := Full) B079K4.full
    (insertPacket (P := Full) B079K5.full
    (insertPacket (P := Full) B079K7.full
    (show ∀ u ∈ ([] : List Packet), Full u from fun _ e => nomatch e)))))))

noncomputable def blocks := inputs.map (fun u => u.parameters.b)

theorem ready (hc : ∀ X, Competitive X → Cover.Constraints X) : Ready blocks :=
  Fused.parts hc covered

theorem count :
    (ids B079K1.batches).length +
    (ids B079K2.batches).length +
    (ids B079K3.batches).length +
    (ids B079K4.batches).length +
    (ids B079K5.batches).length +
    (ids B079K7.batches).length = 20994 := by
  rw [B079K1.count, B079K2.count, B079K3.count, B079K4.count, B079K5.count, B079K7.count]
#print axioms count
#print axioms ready
end Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Mix079
