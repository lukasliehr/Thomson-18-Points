import T18.OrderedFusedSound
import T18.OrderedJobs.B039K0.Result
import T18.OrderedJobs.B039K1.Result
import T18.OrderedJobs.B039K2.Result
import T18.OrderedJobs.B039K3.Result
import T18.OrderedJobs.B039K4.Result
import T18.OrderedJobs.B039K5.Result
import T18.OrderedJobs.B039K6.Result
import T18.OrderedJobs.B039K7.Result

/-! Complete original tag-ten coverage for part 039. Every selector refers to
the corresponding block of the existing graph census. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Part039
open Queue
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 50000
noncomputable def inputs : List Packet := [B039K0.unit, B039K1.unit, B039K2.unit, B039K3.unit, B039K4.unit, B039K5.unit, B039K6.unit, B039K7.unit]
theorem covered : ∀ u ∈ inputs, Full u :=
  (insertPacket (P := Full) B039K0.full
    (insertPacket (P := Full) B039K1.full
    (insertPacket (P := Full) B039K2.full
    (insertPacket (P := Full) B039K3.full
    (insertPacket (P := Full) B039K4.full
    (insertPacket (P := Full) B039K5.full
    (insertPacket (P := Full) B039K6.full
    (insertPacket (P := Full) B039K7.full
    (show ∀ u ∈ ([] : List Packet), Full u from fun _ e => nomatch e)))))))))

noncomputable def blocks := inputs.map (fun u => u.parameters.b)

theorem ready (hc : ∀ X, Competitive X → Cover.Constraints X) : Ready blocks :=
  Fused.parts hc covered

theorem count :
    (ids B039K0.batches).length +
    (ids B039K1.batches).length +
    (ids B039K2.batches).length +
    (ids B039K3.batches).length +
    (ids B039K4.batches).length +
    (ids B039K5.batches).length +
    (ids B039K6.batches).length +
    (ids B039K7.batches).length = 28636 := by
  rw [B039K0.count, B039K1.count, B039K2.count, B039K3.count, B039K4.count, B039K5.count, B039K6.count, B039K7.count]
#print axioms count
#print axioms ready
end Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Part039
