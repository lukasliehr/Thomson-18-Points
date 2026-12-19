import T18.OrderedFusedSound
import T18.OrderedJobs.B069K0.Result
import T18.OrderedJobs.B069K1.Result
import T18.OrderedJobs.B069K2.Result
import T18.OrderedJobs.B069K3.Result
import T18.OrderedJobs.B069K4.Result
import T18.OrderedJobs.B069K5.Result
import T18.OrderedJobs.B069K6.Result
import T18.OrderedJobs.B069K7.Result

/-! Complete original tag-ten coverage for part 069. Every selector refers to
the corresponding block of the existing graph census. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Part069
open Queue
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 50000
noncomputable def inputs : List Packet := [B069K0.unit, B069K1.unit, B069K2.unit, B069K3.unit, B069K4.unit, B069K5.unit, B069K6.unit, B069K7.unit]
theorem covered : ∀ u ∈ inputs, Full u :=
  (insertPacket (P := Full) B069K0.full
    (insertPacket (P := Full) B069K1.full
    (insertPacket (P := Full) B069K2.full
    (insertPacket (P := Full) B069K3.full
    (insertPacket (P := Full) B069K4.full
    (insertPacket (P := Full) B069K5.full
    (insertPacket (P := Full) B069K6.full
    (insertPacket (P := Full) B069K7.full
    (show ∀ u ∈ ([] : List Packet), Full u from fun _ e => nomatch e)))))))))

noncomputable def blocks := inputs.map (fun u => u.parameters.b)

theorem ready (hc : ∀ X, Competitive X → Cover.Constraints X) : Ready blocks :=
  Fused.parts hc covered

theorem count :
    (ids B069K0.batches).length +
    (ids B069K1.batches).length +
    (ids B069K2.batches).length +
    (ids B069K3.batches).length +
    (ids B069K4.batches).length +
    (ids B069K5.batches).length +
    (ids B069K6.batches).length +
    (ids B069K7.batches).length = 28754 := by
  rw [B069K0.count, B069K1.count, B069K2.count, B069K3.count, B069K4.count, B069K5.count, B069K6.count, B069K7.count]
#print axioms count
#print axioms ready
end Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Part069
