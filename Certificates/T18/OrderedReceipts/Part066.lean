import T18.OrderedFusedSound
import T18.OrderedJobs.B066K0.Result
import T18.OrderedJobs.B066K1.Result
import T18.OrderedJobs.B066K2.Result
import T18.OrderedJobs.B066K3.Result
import T18.OrderedJobs.B066K4.Result
import T18.OrderedJobs.B066K5.Result
import T18.OrderedJobs.B066K6.Result
import T18.OrderedJobs.B066K7.Result

/-! Complete original tag-ten coverage for part 066. Every selector refers to
the corresponding block of the existing graph census. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Part066
open Queue
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 50000
noncomputable def inputs : List Packet := [B066K0.unit, B066K1.unit, B066K2.unit, B066K3.unit, B066K4.unit, B066K5.unit, B066K6.unit, B066K7.unit]
theorem covered : ∀ u ∈ inputs, Full u :=
  (insertPacket (P := Full) B066K0.full
    (insertPacket (P := Full) B066K1.full
    (insertPacket (P := Full) B066K2.full
    (insertPacket (P := Full) B066K3.full
    (insertPacket (P := Full) B066K4.full
    (insertPacket (P := Full) B066K5.full
    (insertPacket (P := Full) B066K6.full
    (insertPacket (P := Full) B066K7.full
    (show ∀ u ∈ ([] : List Packet), Full u from fun _ e => nomatch e)))))))))

noncomputable def blocks := inputs.map (fun u => u.parameters.b)

theorem ready (hc : ∀ X, Competitive X → Cover.Constraints X) : Ready blocks :=
  Fused.parts hc covered

theorem count :
    (ids B066K0.batches).length +
    (ids B066K1.batches).length +
    (ids B066K2.batches).length +
    (ids B066K3.batches).length +
    (ids B066K4.batches).length +
    (ids B066K5.batches).length +
    (ids B066K6.batches).length +
    (ids B066K7.batches).length = 28945 := by
  rw [B066K0.count, B066K1.count, B066K2.count, B066K3.count, B066K4.count, B066K5.count, B066K6.count, B066K7.count]
#print axioms count
#print axioms ready
end Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Part066
