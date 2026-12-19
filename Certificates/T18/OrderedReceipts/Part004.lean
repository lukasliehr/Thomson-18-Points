import T18.OrderedFusedSound
import T18.OrderedJobs.B004K0.Result
import T18.OrderedJobs.B004K1.Result
import T18.OrderedJobs.B004K2.Result
import T18.OrderedJobs.B004K3.Result
import T18.OrderedJobs.B004K4.Result
import T18.OrderedJobs.B004K5.Result
import T18.OrderedJobs.B004K6.Result
import T18.OrderedJobs.B004K7.Result

/-! Complete original tag-ten coverage for part 004. Every selector refers to
the corresponding block of the existing graph census. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Part004
open Queue
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 50000
noncomputable def inputs : List Packet := [B004K0.unit, B004K1.unit, B004K2.unit, B004K3.unit, B004K4.unit, B004K5.unit, B004K6.unit, B004K7.unit]
theorem covered : ∀ u ∈ inputs, Full u :=
  (insertPacket (P := Full) B004K0.full
    (insertPacket (P := Full) B004K1.full
    (insertPacket (P := Full) B004K2.full
    (insertPacket (P := Full) B004K3.full
    (insertPacket (P := Full) B004K4.full
    (insertPacket (P := Full) B004K5.full
    (insertPacket (P := Full) B004K6.full
    (insertPacket (P := Full) B004K7.full
    (show ∀ u ∈ ([] : List Packet), Full u from fun _ e => nomatch e)))))))))

noncomputable def blocks := inputs.map (fun u => u.parameters.b)

theorem ready (hc : ∀ X, Competitive X → Cover.Constraints X) : Ready blocks :=
  Fused.parts hc covered

theorem count :
    (ids B004K0.batches).length +
    (ids B004K1.batches).length +
    (ids B004K2.batches).length +
    (ids B004K3.batches).length +
    (ids B004K4.batches).length +
    (ids B004K5.batches).length +
    (ids B004K6.batches).length +
    (ids B004K7.batches).length = 31537 := by
  rw [B004K0.count, B004K1.count, B004K2.count, B004K3.count, B004K4.count, B004K5.count, B004K6.count, B004K7.count]
#print axioms count
#print axioms ready
end Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Part004
