import T18.OrderedFusedSound
import T18.OrderedJobs.B020K0.Result
import T18.OrderedJobs.B020K1.Result
import T18.OrderedJobs.B020K2.Result
import T18.OrderedJobs.B020K3.Result
import T18.OrderedJobs.B020K5.Result
import T18.OrderedJobs.B020K6.Result
import T18.OrderedJobs.B020K7.Result

/-! The complete blocks of part 020, whose other blocks carry earlier exclusions.
Every selector refers to the corresponding block of the existing graph census. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Mix020
open Queue
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 50000
noncomputable def inputs : List Packet := [B020K0.unit, B020K1.unit, B020K2.unit, B020K3.unit, B020K5.unit, B020K6.unit, B020K7.unit]
theorem covered : ∀ u ∈ inputs, Full u :=
  (insertPacket (P := Full) B020K0.full
    (insertPacket (P := Full) B020K1.full
    (insertPacket (P := Full) B020K2.full
    (insertPacket (P := Full) B020K3.full
    (insertPacket (P := Full) B020K5.full
    (insertPacket (P := Full) B020K6.full
    (insertPacket (P := Full) B020K7.full
    (show ∀ u ∈ ([] : List Packet), Full u from fun _ e => nomatch e))))))))

noncomputable def blocks := inputs.map (fun u => u.parameters.b)

theorem ready (hc : ∀ X, Competitive X → Cover.Constraints X) : Ready blocks :=
  Fused.parts hc covered

theorem count :
    (ids B020K0.batches).length +
    (ids B020K1.batches).length +
    (ids B020K2.batches).length +
    (ids B020K3.batches).length +
    (ids B020K5.batches).length +
    (ids B020K6.batches).length +
    (ids B020K7.batches).length = 26272 := by
  rw [B020K0.count, B020K1.count, B020K2.count, B020K3.count, B020K5.count, B020K6.count, B020K7.count]
#print axioms count
#print axioms ready
end Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Mix020
