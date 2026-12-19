import T18.OrderedFusedSound
import T18.OrderedJobs.B028K0.Result
import T18.OrderedJobs.B028K1.Result
import T18.OrderedJobs.B028K2.Result
import T18.OrderedJobs.B028K3.Result
import T18.OrderedJobs.B028K5.Result
import T18.OrderedJobs.B028K6.Result
import T18.OrderedJobs.B028K7.Result

/-! The complete blocks of part 028, whose other blocks carry earlier exclusions.
Every selector refers to the corresponding block of the existing graph census. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Mix028
open Queue
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 50000
noncomputable def inputs : List Packet := [B028K0.unit, B028K1.unit, B028K2.unit, B028K3.unit, B028K5.unit, B028K6.unit, B028K7.unit]
theorem covered : ∀ u ∈ inputs, Full u :=
  (insertPacket (P := Full) B028K0.full
    (insertPacket (P := Full) B028K1.full
    (insertPacket (P := Full) B028K2.full
    (insertPacket (P := Full) B028K3.full
    (insertPacket (P := Full) B028K5.full
    (insertPacket (P := Full) B028K6.full
    (insertPacket (P := Full) B028K7.full
    (show ∀ u ∈ ([] : List Packet), Full u from fun _ e => nomatch e))))))))

noncomputable def blocks := inputs.map (fun u => u.parameters.b)

theorem ready (hc : ∀ X, Competitive X → Cover.Constraints X) : Ready blocks :=
  Fused.parts hc covered

theorem count :
    (ids B028K0.batches).length +
    (ids B028K1.batches).length +
    (ids B028K2.batches).length +
    (ids B028K3.batches).length +
    (ids B028K5.batches).length +
    (ids B028K6.batches).length +
    (ids B028K7.batches).length = 25946 := by
  rw [B028K0.count, B028K1.count, B028K2.count, B028K3.count, B028K5.count, B028K6.count, B028K7.count]
#print axioms count
#print axioms ready
end Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Mix028
