import T18.OrderedFusedSound
import T18.OrderedJobs.B081K0.Result
import T18.OrderedJobs.B081K1.Result
import T18.OrderedJobs.B081K2.Result
import T18.OrderedJobs.B081K3.Result
import T18.OrderedJobs.B081K4.Result
import T18.OrderedJobs.B081K5.Result
import T18.OrderedJobs.B081K6.Result
import T18.OrderedJobs.B081K7.Result

/-! Disjoint whole-block coverage for the eight original blocks of part 081. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Part081
open Queue
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 50000

noncomputable def packets : List Packet := [B081K0.unit, B081K1.unit, B081K2.unit, B081K3.unit, B081K4.unit, B081K5.unit, B081K6.unit, B081K7.unit]
theorem checked : ∀ x ∈ packets, Full x :=
  (insertPacket (P := Full) B081K0.full
    (insertPacket (P := Full) B081K1.full
    (insertPacket (P := Full) B081K2.full
    (insertPacket (P := Full) B081K3.full
    (insertPacket (P := Full) B081K4.full
    (insertPacket (P := Full) B081K5.full
    (insertPacket (P := Full) B081K6.full
    (insertPacket (P := Full) B081K7.full
    (show ∀ x ∈ ([] : List Packet), Full x from fun _ h => nomatch h)))))))))

noncomputable def blocks := packets.map (fun u => u.parameters.b)

theorem ready (hc : ∀ X, Competitive X → Cover.Constraints X) : Ready blocks :=
  Fused.parts hc checked

theorem count :
    (ids B081K0.batches).length +
    (ids B081K1.batches).length +
    (ids B081K2.batches).length +
    (ids B081K3.batches).length +
    (ids B081K4.batches).length +
    (ids B081K5.batches).length +
    (ids B081K6.batches).length +
    (ids B081K7.batches).length = 28669 := by
  rw [B081K0.count, B081K1.count, B081K2.count, B081K3.count, B081K4.count, B081K5.count, B081K6.count, B081K7.count]
#print axioms count
#print axioms ready
end Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Part081
