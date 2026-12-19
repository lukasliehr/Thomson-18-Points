import T18.OrderedFusedSound
import T18.OrderedJobs.B080K1.Result
import T18.OrderedJobs.B080K2.Result
import T18.OrderedJobs.B080K4.Result
import T18.OrderedJobs.B080K5.Result
import T18.OrderedJobs.B080K7.Result

/-! The complete blocks of part 080, whose other blocks carry earlier exclusions.
Every selector refers to the corresponding block of the existing graph census. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Mix080
open Queue
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 50000
noncomputable def inputs : List Packet := [B080K1.unit, B080K2.unit, B080K4.unit, B080K5.unit, B080K7.unit]
theorem covered : ∀ u ∈ inputs, Full u :=
  (insertPacket (P := Full) B080K1.full
    (insertPacket (P := Full) B080K2.full
    (insertPacket (P := Full) B080K4.full
    (insertPacket (P := Full) B080K5.full
    (insertPacket (P := Full) B080K7.full
    (show ∀ u ∈ ([] : List Packet), Full u from fun _ e => nomatch e))))))

noncomputable def blocks := inputs.map (fun u => u.parameters.b)

theorem ready (hc : ∀ X, Competitive X → Cover.Constraints X) : Ready blocks :=
  Fused.parts hc covered

theorem count :
    (ids B080K1.batches).length +
    (ids B080K2.batches).length +
    (ids B080K4.batches).length +
    (ids B080K5.batches).length +
    (ids B080K7.batches).length = 18057 := by
  rw [B080K1.count, B080K2.count, B080K4.count, B080K5.count, B080K7.count]
#print axioms count
#print axioms ready
end Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Mix080
