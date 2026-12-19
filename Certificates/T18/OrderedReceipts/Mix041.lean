import T18.OrderedFusedSound
import T18.OrderedJobs.B041K0.Result
import T18.OrderedJobs.B041K1.Result
import T18.OrderedJobs.B041K2.Result
import T18.OrderedJobs.B041K3.Result
import T18.OrderedJobs.B041K5.Result
import T18.OrderedJobs.B041K6.Result
import T18.OrderedJobs.B041K7.Result

/-! The complete blocks of part 041, whose other blocks carry earlier exclusions.
Every selector refers to the corresponding block of the existing graph census. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Mix041
open Queue
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 50000
noncomputable def inputs : List Packet := [B041K0.unit, B041K1.unit, B041K2.unit, B041K3.unit, B041K5.unit, B041K6.unit, B041K7.unit]
theorem covered : ∀ u ∈ inputs, Full u :=
  (insertPacket (P := Full) B041K0.full
    (insertPacket (P := Full) B041K1.full
    (insertPacket (P := Full) B041K2.full
    (insertPacket (P := Full) B041K3.full
    (insertPacket (P := Full) B041K5.full
    (insertPacket (P := Full) B041K6.full
    (insertPacket (P := Full) B041K7.full
    (show ∀ u ∈ ([] : List Packet), Full u from fun _ e => nomatch e))))))))

noncomputable def blocks := inputs.map (fun u => u.parameters.b)

theorem ready (hc : ∀ X, Competitive X → Cover.Constraints X) : Ready blocks :=
  Fused.parts hc covered

theorem count :
    (ids B041K0.batches).length +
    (ids B041K1.batches).length +
    (ids B041K2.batches).length +
    (ids B041K3.batches).length +
    (ids B041K5.batches).length +
    (ids B041K6.batches).length +
    (ids B041K7.batches).length = 25772 := by
  rw [B041K0.count, B041K1.count, B041K2.count, B041K3.count, B041K5.count, B041K6.count, B041K7.count]
#print axioms count
#print axioms ready
end Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Mix041
