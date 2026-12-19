import T18.OrderedFusedSound
import T18.OrderedJobs.B027K0.Result
import T18.OrderedJobs.B027K1.Result
import T18.OrderedJobs.B027K2.Result
import T18.OrderedJobs.B027K3.Result
import T18.OrderedJobs.B027K4.Result
import T18.OrderedJobs.B027K5.Result
import T18.OrderedJobs.B027K6.Result
import T18.OrderedJobs.B027K7.Result

/-! Complete original tag-ten coverage for part 027. Every selector refers to
the corresponding block of the existing graph census. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Part027
open Queue
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 50000
noncomputable def inputs : List Packet := [B027K0.unit, B027K1.unit, B027K2.unit, B027K3.unit, B027K4.unit, B027K5.unit, B027K6.unit, B027K7.unit]
theorem covered : ∀ u ∈ inputs, Full u :=
  (insertPacket (P := Full) B027K0.full
    (insertPacket (P := Full) B027K1.full
    (insertPacket (P := Full) B027K2.full
    (insertPacket (P := Full) B027K3.full
    (insertPacket (P := Full) B027K4.full
    (insertPacket (P := Full) B027K5.full
    (insertPacket (P := Full) B027K6.full
    (insertPacket (P := Full) B027K7.full
    (show ∀ u ∈ ([] : List Packet), Full u from fun _ e => nomatch e)))))))))

noncomputable def blocks := inputs.map (fun u => u.parameters.b)

theorem ready (hc : ∀ X, Competitive X → Cover.Constraints X) : Ready blocks :=
  Fused.parts hc covered

theorem count :
    (ids B027K0.batches).length +
    (ids B027K1.batches).length +
    (ids B027K2.batches).length +
    (ids B027K3.batches).length +
    (ids B027K4.batches).length +
    (ids B027K5.batches).length +
    (ids B027K6.batches).length +
    (ids B027K7.batches).length = 29896 := by
  rw [B027K0.count, B027K1.count, B027K2.count, B027K3.count, B027K4.count, B027K5.count, B027K6.count, B027K7.count]
#print axioms count
#print axioms ready
end Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Part027
