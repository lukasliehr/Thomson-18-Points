import T18.OrderedFusedSound
import T18.OrderedJobs.B068K0.Result
import T18.OrderedJobs.B068K1.Result
import T18.OrderedJobs.B068K2.Result
import T18.OrderedJobs.B068K3.Result
import T18.OrderedJobs.B068K4.Result
import T18.OrderedJobs.B068K5.Result
import T18.OrderedJobs.B068K7.Result

/-! The complete blocks of part 068, whose other blocks carry earlier exclusions.
Every selector refers to the corresponding block of the existing graph census. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Mix068
open Queue
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 50000
noncomputable def inputs : List Packet := [B068K0.unit, B068K1.unit, B068K2.unit, B068K3.unit, B068K4.unit, B068K5.unit, B068K7.unit]
theorem covered : ∀ u ∈ inputs, Full u :=
  (insertPacket (P := Full) B068K0.full
    (insertPacket (P := Full) B068K1.full
    (insertPacket (P := Full) B068K2.full
    (insertPacket (P := Full) B068K3.full
    (insertPacket (P := Full) B068K4.full
    (insertPacket (P := Full) B068K5.full
    (insertPacket (P := Full) B068K7.full
    (show ∀ u ∈ ([] : List Packet), Full u from fun _ e => nomatch e))))))))

noncomputable def blocks := inputs.map (fun u => u.parameters.b)

theorem ready (hc : ∀ X, Competitive X → Cover.Constraints X) : Ready blocks :=
  Fused.parts hc covered

theorem count :
    (ids B068K0.batches).length +
    (ids B068K1.batches).length +
    (ids B068K2.batches).length +
    (ids B068K3.batches).length +
    (ids B068K4.batches).length +
    (ids B068K5.batches).length +
    (ids B068K7.batches).length = 24122 := by
  rw [B068K0.count, B068K1.count, B068K2.count, B068K3.count, B068K4.count, B068K5.count, B068K7.count]
#print axioms count
#print axioms ready
end Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Mix068
