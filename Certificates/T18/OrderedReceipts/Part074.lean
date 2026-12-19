import T18.OrderedReceipts.B074K3
import T18.OrderedJobs.B074K0.Result
import T18.OrderedJobs.B074K6.Result
import T18.OrderedJobs.B074K1.Result
import T18.OrderedJobs.B074K7.Result
import T18.OrderedJobs.B074K2.Result

/-! Six disjoint ordinary census blocks. The two blocks with prior selections
are outside this theorem. The first block was checked and published separately. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Part074
open Queue
set_option Elab.async false
set_option maxRecDepth 56000
set_option maxHeartbeats 16000000
noncomputable def more : List Packet := [B074K0.unit, B074K6.unit, B074K1.unit, B074K7.unit, B074K2.unit]
theorem allChecked : ∀ t ∈ more, Full t :=
  (insertPacket B074K0.full
    (insertPacket B074K6.full
    (insertPacket B074K1.full
    (insertPacket B074K7.full
    (insertPacket B074K2.full
    (show ∀ t ∈ ([] : List Packet), Full t from fun _ h => nomatch h))))))

noncomputable def afterPilot := more.map (fun r => r.parameters.b)
noncomputable def blocks := [B074K3.params.b] ++ afterPilot

theorem added (hc : ∀ X, Competitive X → Cover.Constraints X) : Ready afterPilot :=
  OrdinaryBatch.parts hc allChecked

theorem ready (hc : ∀ X, Competitive X → Cover.Constraints X) : Ready blocks :=
  Vector.join (B074K3.ready hc) (added hc)

theorem count :
    (ids B074K3.batches).length +
    (ids B074K0.batches).length +
    (ids B074K6.batches).length +
    (ids B074K1.batches).length +
    (ids B074K7.batches).length +
    (ids B074K2.batches).length = 21132 := by
  rw [B074K3.count, B074K0.count, B074K6.count, B074K1.count, B074K7.count, B074K2.count] <;> rfl

#print axioms count
#print axioms added
#print axioms ready
end Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.Part074
