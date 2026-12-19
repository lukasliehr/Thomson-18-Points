import T18.PriorPackets
import T18.OrderedJobs.B067K3.Result
import T18.OrderedJobs.B075K4.Result

/-! Every tag-ten slot is marked by a fresh packet or a previous exclusion. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.PriorB067K3B075K4
set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 80000000

theorem certified0 : Prior.Packets.Certified Fused.B067K3.unit :=
  .fused Fused.B067K3.paid (by decide +kernel)

theorem certified1 : Prior.Packets.Certified Fused.B075K4.unit :=
  .fused Fused.B075K4.paid (by decide +kernel)

noncomputable def inputs : List Packet := [Fused.B067K3.unit, Fused.B075K4.unit]
noncomputable def blocks := Prior.Packets.blocks inputs
theorem accepted : Prior.Packets.Accepted inputs := (Prior.Packets.insert certified0 (Prior.Packets.insert certified1 Prior.Packets.empty))
theorem count : (ids Fused.B067K3.batches).length +
    (ids Fused.B075K4.batches).length = 6660 := by
  rw [Fused.B067K3.count, Fused.B075K4.count]
theorem reused : (Prior.Catalog.slots Fused.B067K3.params.b).length +
    (Prior.Catalog.slots Fused.B075K4.params.b).length = 62 := by decide +kernel
#print axioms accepted
#print axioms count
#print axioms reused
end Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.PriorB067K3B075K4
