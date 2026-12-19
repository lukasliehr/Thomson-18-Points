import T18.OrderedFusedSound
import T18.OrderedJobs.B016K0.Result
import T18.OrderedJobs.B016K1.Result
import T18.OrderedJobs.B016K3.Result
import T18.OrderedJobs.B016K4.Result
import T18.OrderedJobs.B016K5.Result
import T18.OrderedJobs.B016K6.Result

/-! The complete blocks of part 016, whose other blocks carry earlier exclusions.
Every selector refers to the corresponding block of the existing graph census. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Mix016
open Queue
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 50000
noncomputable def inputs : List Packet := [B016K0.unit, B016K1.unit, B016K3.unit, B016K4.unit, B016K5.unit, B016K6.unit]
theorem covered : ∀ u ∈ inputs, Full u :=
  (insertPacket (P := Full) B016K0.full
    (insertPacket (P := Full) B016K1.full
    (insertPacket (P := Full) B016K3.full
    (insertPacket (P := Full) B016K4.full
    (insertPacket (P := Full) B016K5.full
    (insertPacket (P := Full) B016K6.full
    (show ∀ u ∈ ([] : List Packet), Full u from fun _ e => nomatch e)))))))

noncomputable def blocks := inputs.map (fun u => u.parameters.b)

theorem ready (hc : ∀ X, Competitive X → Cover.Constraints X) : Ready blocks :=
  Fused.parts hc covered

theorem count :
    (ids B016K0.batches).length +
    (ids B016K1.batches).length +
    (ids B016K3.batches).length +
    (ids B016K4.batches).length +
    (ids B016K5.batches).length +
    (ids B016K6.batches).length = 23185 := by
  rw [B016K0.count, B016K1.count, B016K3.count, B016K4.count, B016K5.count, B016K6.count]
#print axioms count
#print axioms ready
end Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Fused.Mix016
