import T18.OrderedFusedSound
import T18.OrderedJobs.B055K0.Result
import T18.OrderedJobs.B055K1.Result
import T18.OrderedJobs.B055K2.Result
import T18.OrderedJobs.B055K3.Result
import T18.OrderedJobs.B055K4.Result
import T18.OrderedJobs.B055K5.Result
import T18.OrderedJobs.B055K6.Result
import T18.OrderedJobs.B055K7.Result

/-! Complete original tag-ten coverage for part 055. Every selector refers to
the corresponding block of the existing graph census. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Part055
open Queue
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 50000
noncomputable def inputs : List Packet := [B055K0.unit, B055K1.unit, B055K2.unit, B055K3.unit, B055K4.unit, B055K5.unit, B055K6.unit, B055K7.unit]
theorem covered : ∀ u ∈ inputs, Full u :=
  (insertPacket (P := Full) B055K0.full
    (insertPacket (P := Full) B055K1.full
    (insertPacket (P := Full) B055K2.full
    (insertPacket (P := Full) B055K3.full
    (insertPacket (P := Full) B055K4.full
    (insertPacket (P := Full) B055K5.full
    (insertPacket (P := Full) B055K6.full
    (insertPacket (P := Full) B055K7.full
    (show ∀ u ∈ ([] : List Packet), Full u from fun _ e => nomatch e)))))))))

noncomputable def blocks := inputs.map (fun u => u.parameters.b)

theorem ready (hc : ∀ X, Competitive X → Cover.Constraints X) : Ready blocks :=
  Fused.parts hc covered

theorem count :
    (ids B055K0.batches).length +
    (ids B055K1.batches).length +
    (ids B055K2.batches).length +
    (ids B055K3.batches).length +
    (ids B055K4.batches).length +
    (ids B055K5.batches).length +
    (ids B055K6.batches).length +
    (ids B055K7.batches).length = 29452 := by
  rw [B055K0.count, B055K1.count, B055K2.count, B055K3.count, B055K4.count, B055K5.count, B055K6.count, B055K7.count]
#print axioms count
#print axioms ready
end Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Part055
