import T18.OrderedFusedSound
import T18.OrderedJobs.B072K0.Result
import T18.OrderedJobs.B072K1.Result
import T18.OrderedJobs.B072K2.Result
import T18.OrderedJobs.B072K3.Result
import T18.OrderedJobs.B072K4.Result
import T18.OrderedJobs.B072K6.Result
import T18.OrderedJobs.B072K7.Result

/-! The complete blocks of part 072, whose other blocks carry earlier exclusions.
Every selector refers to the corresponding block of the existing graph census. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Mix072
open Queue
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 50000
noncomputable def inputs : List Packet := [B072K0.unit, B072K1.unit, B072K2.unit, B072K3.unit, B072K4.unit, B072K6.unit, B072K7.unit]
theorem covered : ∀ u ∈ inputs, Full u :=
  (insertPacket (P := Full) B072K0.full
    (insertPacket (P := Full) B072K1.full
    (insertPacket (P := Full) B072K2.full
    (insertPacket (P := Full) B072K3.full
    (insertPacket (P := Full) B072K4.full
    (insertPacket (P := Full) B072K6.full
    (insertPacket (P := Full) B072K7.full
    (show ∀ u ∈ ([] : List Packet), Full u from fun _ e => nomatch e))))))))

noncomputable def blocks := inputs.map (fun u => u.parameters.b)

theorem ready (hc : ∀ X, Competitive X → Cover.Constraints X) : Ready blocks :=
  Fused.parts hc covered

theorem count :
    (ids B072K0.batches).length +
    (ids B072K1.batches).length +
    (ids B072K2.batches).length +
    (ids B072K3.batches).length +
    (ids B072K4.batches).length +
    (ids B072K6.batches).length +
    (ids B072K7.batches).length = 25181 := by
  rw [B072K0.count, B072K1.count, B072K2.count, B072K3.count, B072K4.count, B072K6.count, B072K7.count]
#print axioms count
#print axioms ready
end Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Mix072
