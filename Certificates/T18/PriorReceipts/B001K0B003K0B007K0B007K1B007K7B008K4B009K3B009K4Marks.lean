import T18.PriorPackets
import T18.OrderedJobs.B001K0.Result
import T18.OrderedJobs.B003K0.Result
import T18.OrderedJobs.B007K0.Result
import T18.OrderedJobs.B007K1.Result
import T18.OrderedJobs.B007K7.Result
import T18.OrderedJobs.B008K4.Result
import T18.OrderedJobs.B009K3.Result
import T18.OrderedJobs.B009K4.Result

/-! Every tag-ten slot is marked by a fresh packet or a previous exclusion. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.PriorB001K0B003K0B007K0B007K1B007K7B008K4B009K3B009K4
set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 80000000

theorem certified0 : Prior.Packets.Certified Fused.B001K0.unit :=
  .fused Fused.B001K0.paid (by decide +kernel)

theorem certified1 : Prior.Packets.Certified Fused.B003K0.unit :=
  .fused Fused.B003K0.paid (by decide +kernel)

theorem certified2 : Prior.Packets.Certified Fused.B007K0.unit :=
  .fused Fused.B007K0.paid (by decide +kernel)

theorem certified3 : Prior.Packets.Certified Fused.B007K1.unit :=
  .fused Fused.B007K1.paid (by decide +kernel)

theorem certified4 : Prior.Packets.Certified Fused.B007K7.unit :=
  .fused Fused.B007K7.paid (by decide +kernel)

theorem certified5 : Prior.Packets.Certified Fused.B008K4.unit :=
  .fused Fused.B008K4.paid (by decide +kernel)

theorem certified6 : Prior.Packets.Certified Fused.B009K3.unit :=
  .fused Fused.B009K3.paid (by decide +kernel)

theorem certified7 : Prior.Packets.Certified Fused.B009K4.unit :=
  .fused Fused.B009K4.paid (by decide +kernel)

noncomputable def inputs : List Packet := [Fused.B001K0.unit, Fused.B003K0.unit, Fused.B007K0.unit, Fused.B007K1.unit, Fused.B007K7.unit, Fused.B008K4.unit, Fused.B009K3.unit, Fused.B009K4.unit]
noncomputable def blocks := Prior.Packets.blocks inputs
theorem accepted : Prior.Packets.Accepted inputs := (Prior.Packets.insert certified0 (Prior.Packets.insert certified1 (Prior.Packets.insert certified2 (Prior.Packets.insert certified3 (Prior.Packets.insert certified4 (Prior.Packets.insert certified5 (Prior.Packets.insert certified6 (Prior.Packets.insert certified7 Prior.Packets.empty))))))))
theorem count : (ids Fused.B001K0.batches).length +
    (ids Fused.B003K0.batches).length +
    (ids Fused.B007K0.batches).length +
    (ids Fused.B007K1.batches).length +
    (ids Fused.B007K7.batches).length +
    (ids Fused.B008K4.batches).length +
    (ids Fused.B009K3.batches).length +
    (ids Fused.B009K4.batches).length = 30760 := by
  rw [Fused.B001K0.count, Fused.B003K0.count, Fused.B007K0.count, Fused.B007K1.count, Fused.B007K7.count, Fused.B008K4.count, Fused.B009K3.count, Fused.B009K4.count]
theorem reused : (Prior.Catalog.slots Fused.B001K0.params.b).length +
    (Prior.Catalog.slots Fused.B003K0.params.b).length +
    (Prior.Catalog.slots Fused.B007K0.params.b).length +
    (Prior.Catalog.slots Fused.B007K1.params.b).length +
    (Prior.Catalog.slots Fused.B007K7.params.b).length +
    (Prior.Catalog.slots Fused.B008K4.params.b).length +
    (Prior.Catalog.slots Fused.B009K3.params.b).length +
    (Prior.Catalog.slots Fused.B009K4.params.b).length = 51 := by decide +kernel
#print axioms accepted
#print axioms count
#print axioms reused
end Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.PriorB001K0B003K0B007K0B007K1B007K7B008K4B009K3B009K4
