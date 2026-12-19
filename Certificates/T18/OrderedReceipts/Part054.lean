import T18.OrderedFusedSound
import T18.OrderedJobs.B054K0.Result
import T18.OrderedJobs.B054K1.Result
import T18.OrderedJobs.B054K2.Result
import T18.OrderedJobs.B054K3.Result
import T18.OrderedJobs.B054K4.Result
import T18.OrderedJobs.B054K5.Result
import T18.OrderedJobs.B054K6.Result
import T18.OrderedJobs.B054K7.Result

/-! Complete original tag-ten coverage for part 054. Every selector refers to
the corresponding block of the existing graph census. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Part054
open Queue
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 50000
noncomputable def inputs : List Packet := [B054K0.unit, B054K1.unit, B054K2.unit, B054K3.unit, B054K4.unit, B054K5.unit, B054K6.unit, B054K7.unit]
theorem covered : ∀ u ∈ inputs, Full u :=
  (insertPacket (P := Full) B054K0.full
    (insertPacket (P := Full) B054K1.full
    (insertPacket (P := Full) B054K2.full
    (insertPacket (P := Full) B054K3.full
    (insertPacket (P := Full) B054K4.full
    (insertPacket (P := Full) B054K5.full
    (insertPacket (P := Full) B054K6.full
    (insertPacket (P := Full) B054K7.full
    (show ∀ u ∈ ([] : List Packet), Full u from fun _ e => nomatch e)))))))))

noncomputable def blocks := inputs.map (fun u => u.parameters.b)

theorem ready (hc : ∀ X, Competitive X → Cover.Constraints X) : Ready blocks :=
  Fused.parts hc covered

theorem count :
    (ids B054K0.batches).length +
    (ids B054K1.batches).length +
    (ids B054K2.batches).length +
    (ids B054K3.batches).length +
    (ids B054K4.batches).length +
    (ids B054K5.batches).length +
    (ids B054K6.batches).length +
    (ids B054K7.batches).length = 29231 := by
  rw [B054K0.count, B054K1.count, B054K2.count, B054K3.count, B054K4.count, B054K5.count, B054K6.count, B054K7.count]
#print axioms count
#print axioms ready
end Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Part054
