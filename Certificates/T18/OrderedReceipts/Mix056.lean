import T18.OrderedFusedSound
import T18.OrderedJobs.B056K0.Result
import T18.OrderedJobs.B056K1.Result
import T18.OrderedJobs.B056K2.Result
import T18.OrderedJobs.B056K3.Result
import T18.OrderedJobs.B056K4.Result
import T18.OrderedJobs.B056K5.Result
import T18.OrderedJobs.B056K7.Result

/-! The complete blocks of part 056, whose other blocks carry earlier exclusions.
Every selector refers to the corresponding block of the existing graph census. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Mix056
open Queue
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 50000
noncomputable def inputs : List Packet := [B056K0.unit, B056K1.unit, B056K2.unit, B056K3.unit, B056K4.unit, B056K5.unit, B056K7.unit]
theorem covered : ∀ u ∈ inputs, Full u :=
  (insertPacket (P := Full) B056K0.full
    (insertPacket (P := Full) B056K1.full
    (insertPacket (P := Full) B056K2.full
    (insertPacket (P := Full) B056K3.full
    (insertPacket (P := Full) B056K4.full
    (insertPacket (P := Full) B056K5.full
    (insertPacket (P := Full) B056K7.full
    (show ∀ u ∈ ([] : List Packet), Full u from fun _ e => nomatch e))))))))

noncomputable def blocks := inputs.map (fun u => u.parameters.b)

theorem ready (hc : ∀ X, Competitive X → Cover.Constraints X) : Ready blocks :=
  Fused.parts hc covered

theorem count :
    (ids B056K0.batches).length +
    (ids B056K1.batches).length +
    (ids B056K2.batches).length +
    (ids B056K3.batches).length +
    (ids B056K4.batches).length +
    (ids B056K5.batches).length +
    (ids B056K7.batches).length = 24667 := by
  rw [B056K0.count, B056K1.count, B056K2.count, B056K3.count, B056K4.count, B056K5.count, B056K7.count]
#print axioms count
#print axioms ready
end Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Mix056
