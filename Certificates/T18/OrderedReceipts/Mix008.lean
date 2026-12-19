import T18.OrderedFusedSound
import T18.OrderedJobs.B008K0.Result
import T18.OrderedJobs.B008K1.Result
import T18.OrderedJobs.B008K2.Result
import T18.OrderedJobs.B008K3.Result
import T18.OrderedJobs.B008K5.Result
import T18.OrderedJobs.B008K6.Result
import T18.OrderedJobs.B008K7.Result

/-! The complete blocks of part 008, whose other blocks carry earlier exclusions.
Every selector refers to the corresponding block of the existing graph census. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Mix008
open Queue
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 50000
noncomputable def inputs : List Packet := [B008K0.unit, B008K1.unit, B008K2.unit, B008K3.unit, B008K5.unit, B008K6.unit, B008K7.unit]
theorem covered : ∀ u ∈ inputs, Full u :=
  (insertPacket (P := Full) B008K0.full
    (insertPacket (P := Full) B008K1.full
    (insertPacket (P := Full) B008K2.full
    (insertPacket (P := Full) B008K3.full
    (insertPacket (P := Full) B008K5.full
    (insertPacket (P := Full) B008K6.full
    (insertPacket (P := Full) B008K7.full
    (show ∀ u ∈ ([] : List Packet), Full u from fun _ e => nomatch e))))))))

noncomputable def blocks := inputs.map (fun u => u.parameters.b)

theorem ready (hc : ∀ X, Competitive X → Cover.Constraints X) : Ready blocks :=
  Fused.parts hc covered

theorem count :
    (ids B008K0.batches).length +
    (ids B008K1.batches).length +
    (ids B008K2.batches).length +
    (ids B008K3.batches).length +
    (ids B008K5.batches).length +
    (ids B008K6.batches).length +
    (ids B008K7.batches).length = 26801 := by
  rw [B008K0.count, B008K1.count, B008K2.count, B008K3.count, B008K5.count, B008K6.count, B008K7.count]
#print axioms count
#print axioms ready
end Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Mix008
