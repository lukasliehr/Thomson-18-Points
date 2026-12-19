import T18.OrderedFusedSound
import T18.OrderedJobs.B044K0.Result
import T18.OrderedJobs.B044K1.Result
import T18.OrderedJobs.B044K2.Result
import T18.OrderedJobs.B044K3.Result
import T18.OrderedJobs.B044K4.Result
import T18.OrderedJobs.B044K5.Result
import T18.OrderedJobs.B044K6.Result
import T18.OrderedJobs.B044K7.Result

/-! Complete original tag-ten coverage for part 044. Every selector refers to
the corresponding block of the existing graph census. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Part044
open Queue
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 50000
noncomputable def inputs : List Packet := [B044K0.unit, B044K1.unit, B044K2.unit, B044K3.unit, B044K4.unit, B044K5.unit, B044K6.unit, B044K7.unit]
theorem covered : ∀ u ∈ inputs, Full u :=
  (insertPacket (P := Full) B044K0.full
    (insertPacket (P := Full) B044K1.full
    (insertPacket (P := Full) B044K2.full
    (insertPacket (P := Full) B044K3.full
    (insertPacket (P := Full) B044K4.full
    (insertPacket (P := Full) B044K5.full
    (insertPacket (P := Full) B044K6.full
    (insertPacket (P := Full) B044K7.full
    (show ∀ u ∈ ([] : List Packet), Full u from fun _ e => nomatch e)))))))))

noncomputable def blocks := inputs.map (fun u => u.parameters.b)

theorem ready (hc : ∀ X, Competitive X → Cover.Constraints X) : Ready blocks :=
  Fused.parts hc covered

theorem count :
    (ids B044K0.batches).length +
    (ids B044K1.batches).length +
    (ids B044K2.batches).length +
    (ids B044K3.batches).length +
    (ids B044K4.batches).length +
    (ids B044K5.batches).length +
    (ids B044K6.batches).length +
    (ids B044K7.batches).length = 30378 := by
  rw [B044K0.count, B044K1.count, B044K2.count, B044K3.count, B044K4.count, B044K5.count, B044K6.count, B044K7.count]
#print axioms count
#print axioms ready
end Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Part044
