import T18.PriorPackets
import T18.OrderedJobs.B014K0.Result
import T18.OrderedJobs.B014K2.Result
import T18.OrderedJobs.B014K6.Result
import T18.OrderedJobs.B014K7.Result
import T18.OrderedJobs.B015K3.Result
import T18.OrderedJobs.B015K4.Result
import T18.OrderedJobs.B015K5.Result
import T18.OrderedJobs.B015K7.Result

/-! Every tag-ten slot is marked by a fresh packet or a previous exclusion. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.PriorB014K0B014K2B014K6B014K7B015K3B015K4B015K5B015K7
set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 80000000

theorem certified0 : Prior.Packets.Certified Fused.B014K0.unit :=
  .fused Fused.B014K0.paid (by decide +kernel)

theorem certified1 : Prior.Packets.Certified Fused.B014K2.unit :=
  .fused Fused.B014K2.paid (by decide +kernel)

theorem certified2 : Prior.Packets.Certified Fused.B014K6.unit :=
  .fused Fused.B014K6.paid (by decide +kernel)

theorem certified3 : Prior.Packets.Certified Fused.B014K7.unit :=
  .fused Fused.B014K7.paid (by decide +kernel)

theorem certified4 : Prior.Packets.Certified Fused.B015K3.unit :=
  .fused Fused.B015K3.paid (by decide +kernel)

theorem certified5 : Prior.Packets.Certified Fused.B015K4.unit :=
  .fused Fused.B015K4.paid (by decide +kernel)

theorem certified6 : Prior.Packets.Certified Fused.B015K5.unit :=
  .fused Fused.B015K5.paid (by decide +kernel)

theorem certified7 : Prior.Packets.Certified Fused.B015K7.unit :=
  .fused Fused.B015K7.paid (by decide +kernel)

noncomputable def inputs : List Packet := [Fused.B014K0.unit, Fused.B014K2.unit, Fused.B014K6.unit, Fused.B014K7.unit, Fused.B015K3.unit, Fused.B015K4.unit, Fused.B015K5.unit, Fused.B015K7.unit]
noncomputable def blocks := Prior.Packets.blocks inputs
theorem accepted : Prior.Packets.Accepted inputs := (Prior.Packets.insert certified0 (Prior.Packets.insert certified1 (Prior.Packets.insert certified2 (Prior.Packets.insert certified3 (Prior.Packets.insert certified4 (Prior.Packets.insert certified5 (Prior.Packets.insert certified6 (Prior.Packets.insert certified7 Prior.Packets.empty))))))))
theorem count : (ids Fused.B014K0.batches).length +
    (ids Fused.B014K2.batches).length +
    (ids Fused.B014K6.batches).length +
    (ids Fused.B014K7.batches).length +
    (ids Fused.B015K3.batches).length +
    (ids Fused.B015K4.batches).length +
    (ids Fused.B015K5.batches).length +
    (ids Fused.B015K7.batches).length = 31019 := by
  rw [Fused.B014K0.count, Fused.B014K2.count, Fused.B014K6.count, Fused.B014K7.count, Fused.B015K3.count, Fused.B015K4.count, Fused.B015K5.count, Fused.B015K7.count]
theorem reused : (Prior.Catalog.slots Fused.B014K0.params.b).length +
    (Prior.Catalog.slots Fused.B014K2.params.b).length +
    (Prior.Catalog.slots Fused.B014K6.params.b).length +
    (Prior.Catalog.slots Fused.B014K7.params.b).length +
    (Prior.Catalog.slots Fused.B015K3.params.b).length +
    (Prior.Catalog.slots Fused.B015K4.params.b).length +
    (Prior.Catalog.slots Fused.B015K5.params.b).length +
    (Prior.Catalog.slots Fused.B015K7.params.b).length = 56 := by decide +kernel
#print axioms accepted
#print axioms count
#print axioms reused
end Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.PriorB014K0B014K2B014K6B014K7B015K3B015K4B015K5B015K7
