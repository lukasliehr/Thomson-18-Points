import T18.OrderedFusedSound
import T18.OrderedJobs.B046K0.Result
import T18.OrderedJobs.B046K1.Result
import T18.OrderedJobs.B046K2.Result
import T18.OrderedJobs.B046K3.Result
import T18.OrderedJobs.B046K4.Result
import T18.OrderedJobs.B046K5.Result
import T18.OrderedJobs.B046K6.Result
import T18.OrderedJobs.B046K7.Result

/-! Complete original tag-ten coverage for part 046. Every selector refers to
the corresponding block of the existing graph census. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Part046
open Queue
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 50000
noncomputable def inputs : List Packet := [B046K0.unit, B046K1.unit, B046K2.unit, B046K3.unit, B046K4.unit, B046K5.unit, B046K6.unit, B046K7.unit]
theorem covered : ∀ u ∈ inputs, Full u :=
  (insertPacket (P := Full) B046K0.full
    (insertPacket (P := Full) B046K1.full
    (insertPacket (P := Full) B046K2.full
    (insertPacket (P := Full) B046K3.full
    (insertPacket (P := Full) B046K4.full
    (insertPacket (P := Full) B046K5.full
    (insertPacket (P := Full) B046K6.full
    (insertPacket (P := Full) B046K7.full
    (show ∀ u ∈ ([] : List Packet), Full u from fun _ e => nomatch e)))))))))

noncomputable def blocks := inputs.map (fun u => u.parameters.b)

theorem ready (hc : ∀ X, Competitive X → Cover.Constraints X) : Ready blocks :=
  Fused.parts hc covered

theorem count :
    (ids B046K0.batches).length +
    (ids B046K1.batches).length +
    (ids B046K2.batches).length +
    (ids B046K3.batches).length +
    (ids B046K4.batches).length +
    (ids B046K5.batches).length +
    (ids B046K6.batches).length +
    (ids B046K7.batches).length = 29063 := by
  rw [B046K0.count, B046K1.count, B046K2.count, B046K3.count, B046K4.count, B046K5.count, B046K6.count, B046K7.count]
#print axioms count
#print axioms ready
end Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Part046
