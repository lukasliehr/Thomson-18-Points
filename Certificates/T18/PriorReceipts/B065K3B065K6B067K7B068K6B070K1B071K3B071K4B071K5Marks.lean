import T18.PriorPackets
import T18.OrderedJobs.B065K3.Result
import T18.OrderedJobs.B065K6.Result
import T18.OrderedJobs.B067K7.Result
import T18.OrderedJobs.B068K6.Result
import T18.OrderedJobs.B070K1.Result
import T18.OrderedJobs.B071K3.Result
import T18.OrderedJobs.B071K4.Result
import T18.OrderedJobs.B071K5.Result

/-! Every tag-ten slot is marked by a fresh packet or a previous exclusion. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.PriorB065K3B065K6B067K7B068K6B070K1B071K3B071K4B071K5
set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 80000000

theorem certified0 : Prior.Packets.Certified Fused.B065K3.unit :=
  .fused Fused.B065K3.paid (by decide +kernel)

theorem certified1 : Prior.Packets.Certified Fused.B065K6.unit :=
  .fused Fused.B065K6.paid (by decide +kernel)

theorem certified2 : Prior.Packets.Certified Fused.B067K7.unit :=
  .fused Fused.B067K7.paid (by decide +kernel)

theorem certified3 : Prior.Packets.Certified Fused.B068K6.unit :=
  .fused Fused.B068K6.paid (by decide +kernel)

theorem certified4 : Prior.Packets.Certified Fused.B070K1.unit :=
  .fused Fused.B070K1.paid (by decide +kernel)

theorem certified5 : Prior.Packets.Certified Fused.B071K3.unit :=
  .fused Fused.B071K3.paid (by decide +kernel)

theorem certified6 : Prior.Packets.Certified Fused.B071K4.unit :=
  .fused Fused.B071K4.paid (by decide +kernel)

theorem certified7 : Prior.Packets.Certified Fused.B071K5.unit :=
  .fused Fused.B071K5.paid (by decide +kernel)

noncomputable def inputs : List Packet := [Fused.B065K3.unit, Fused.B065K6.unit, Fused.B067K7.unit, Fused.B068K6.unit, Fused.B070K1.unit, Fused.B071K3.unit, Fused.B071K4.unit, Fused.B071K5.unit]
noncomputable def blocks := Prior.Packets.blocks inputs
theorem accepted : Prior.Packets.Accepted inputs := (Prior.Packets.insert certified0 (Prior.Packets.insert certified1 (Prior.Packets.insert certified2 (Prior.Packets.insert certified3 (Prior.Packets.insert certified4 (Prior.Packets.insert certified5 (Prior.Packets.insert certified6 (Prior.Packets.insert certified7 Prior.Packets.empty))))))))
theorem count : (ids Fused.B065K3.batches).length +
    (ids Fused.B065K6.batches).length +
    (ids Fused.B067K7.batches).length +
    (ids Fused.B068K6.batches).length +
    (ids Fused.B070K1.batches).length +
    (ids Fused.B071K3.batches).length +
    (ids Fused.B071K4.batches).length +
    (ids Fused.B071K5.batches).length = 28848 := by
  rw [Fused.B065K3.count, Fused.B065K6.count, Fused.B067K7.count, Fused.B068K6.count, Fused.B070K1.count, Fused.B071K3.count, Fused.B071K4.count, Fused.B071K5.count]
theorem reused : (Prior.Catalog.slots Fused.B065K3.params.b).length +
    (Prior.Catalog.slots Fused.B065K6.params.b).length +
    (Prior.Catalog.slots Fused.B067K7.params.b).length +
    (Prior.Catalog.slots Fused.B068K6.params.b).length +
    (Prior.Catalog.slots Fused.B070K1.params.b).length +
    (Prior.Catalog.slots Fused.B071K3.params.b).length +
    (Prior.Catalog.slots Fused.B071K4.params.b).length +
    (Prior.Catalog.slots Fused.B071K5.params.b).length = 66 := by decide +kernel
#print axioms accepted
#print axioms count
#print axioms reused
end Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.PriorB065K3B065K6B067K7B068K6B070K1B071K3B071K4B071K5
