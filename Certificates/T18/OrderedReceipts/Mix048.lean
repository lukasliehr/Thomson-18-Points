import T18.OrderedFusedSound
import T18.OrderedJobs.B048K0.Result
import T18.OrderedJobs.B048K1.Result
import T18.OrderedJobs.B048K2.Result
import T18.OrderedJobs.B048K3.Result
import T18.OrderedJobs.B048K4.Result
import T18.OrderedJobs.B048K6.Result
import T18.OrderedJobs.B048K7.Result

/-! The complete blocks of part 048, whose other blocks carry earlier exclusions.
Every selector refers to the corresponding block of the existing graph census. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Mix048
open Queue
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 50000
noncomputable def inputs : List Packet := [B048K0.unit, B048K1.unit, B048K2.unit, B048K3.unit, B048K4.unit, B048K6.unit, B048K7.unit]
theorem covered : ∀ u ∈ inputs, Full u :=
  (insertPacket (P := Full) B048K0.full
    (insertPacket (P := Full) B048K1.full
    (insertPacket (P := Full) B048K2.full
    (insertPacket (P := Full) B048K3.full
    (insertPacket (P := Full) B048K4.full
    (insertPacket (P := Full) B048K6.full
    (insertPacket (P := Full) B048K7.full
    (show ∀ u ∈ ([] : List Packet), Full u from fun _ e => nomatch e))))))))

noncomputable def blocks := inputs.map (fun u => u.parameters.b)

theorem ready (hc : ∀ X, Competitive X → Cover.Constraints X) : Ready blocks :=
  Fused.parts hc covered

theorem count :
    (ids B048K0.batches).length +
    (ids B048K1.batches).length +
    (ids B048K2.batches).length +
    (ids B048K3.batches).length +
    (ids B048K4.batches).length +
    (ids B048K6.batches).length +
    (ids B048K7.batches).length = 24831 := by
  rw [B048K0.count, B048K1.count, B048K2.count, B048K3.count, B048K4.count, B048K6.count, B048K7.count]
#print axioms count
#print axioms ready
end Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Mix048
