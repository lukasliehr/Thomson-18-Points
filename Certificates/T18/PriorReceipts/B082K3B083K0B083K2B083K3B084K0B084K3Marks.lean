import T18.PriorPackets
import T18.OrderedJobs.B082K3.Result
import T18.OrderedJobs.B083K0.Result
import T18.OrderedJobs.B083K2.Result
import T18.OrderedJobs.B083K3.Result
import T18.OrderedJobs.B084K0.Result
import T18.OrderedJobs.B084K3.Result

/-! Every tag-ten slot is marked by a fresh packet or a previous exclusion. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.PriorB082K3B083K0B083K2B083K3B084K0B084K3
set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 80000000

theorem certified0 : Prior.Packets.Certified Fused.B082K3.unit :=
  .fused Fused.B082K3.paid (by decide +kernel)

theorem certified1 : Prior.Packets.Certified Fused.B083K0.unit :=
  .fused Fused.B083K0.paid (by decide +kernel)

theorem certified2 : Prior.Packets.Certified Fused.B083K2.unit :=
  .fused Fused.B083K2.paid (by decide +kernel)

theorem certified3 : Prior.Packets.Certified Fused.B083K3.unit :=
  .fused Fused.B083K3.paid (by decide +kernel)

theorem certified4 : Prior.Packets.Certified Fused.B084K0.unit :=
  .fused Fused.B084K0.paid (by decide +kernel)

theorem certified5 : Prior.Packets.Certified Fused.B084K3.unit :=
  .fused Fused.B084K3.paid (by decide +kernel)

noncomputable def inputs : List Packet := [Fused.B082K3.unit, Fused.B083K0.unit, Fused.B083K2.unit, Fused.B083K3.unit, Fused.B084K0.unit, Fused.B084K3.unit]
noncomputable def blocks := Prior.Packets.blocks inputs
theorem accepted : Prior.Packets.Accepted inputs := (Prior.Packets.insert certified0 (Prior.Packets.insert certified1 (Prior.Packets.insert certified2 (Prior.Packets.insert certified3 (Prior.Packets.insert certified4 (Prior.Packets.insert certified5 Prior.Packets.empty))))))
theorem count : (ids Fused.B082K3.batches).length +
    (ids Fused.B083K0.batches).length +
    (ids Fused.B083K2.batches).length +
    (ids Fused.B083K3.batches).length +
    (ids Fused.B084K0.batches).length +
    (ids Fused.B084K3.batches).length = 21352 := by
  rw [Fused.B082K3.count, Fused.B083K0.count, Fused.B083K2.count, Fused.B083K3.count, Fused.B084K0.count, Fused.B084K3.count]
theorem reused : (Prior.Catalog.slots Fused.B082K3.params.b).length +
    (Prior.Catalog.slots Fused.B083K0.params.b).length +
    (Prior.Catalog.slots Fused.B083K2.params.b).length +
    (Prior.Catalog.slots Fused.B083K3.params.b).length +
    (Prior.Catalog.slots Fused.B084K0.params.b).length +
    (Prior.Catalog.slots Fused.B084K3.params.b).length = 48 := by decide +kernel
#print axioms accepted
#print axioms count
#print axioms reused
end Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.PriorB082K3B083K0B083K2B083K3B084K0B084K3
