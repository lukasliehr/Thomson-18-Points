import T18.PriorPackets
import T18.OrderedJobs.B041K4.Result
import T18.OrderedJobs.B042K1.Result
import T18.OrderedJobs.B043K0.Result
import T18.OrderedJobs.B045K0.Result
import T18.OrderedJobs.B045K3.Result
import T18.OrderedJobs.B045K6.Result
import T18.OrderedJobs.B047K6.Result
import T18.OrderedJobs.B048K5.Result

/-! Every tag-ten slot is marked by a fresh packet or a previous exclusion. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.PriorB041K4B042K1B043K0B045K0B045K3B045K6B047K6B048K5
set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 80000000

theorem certified0 : Prior.Packets.Certified Fused.B041K4.unit :=
  .fused Fused.B041K4.paid (by decide +kernel)

theorem certified1 : Prior.Packets.Certified Fused.B042K1.unit :=
  .fused Fused.B042K1.paid (by decide +kernel)

theorem certified2 : Prior.Packets.Certified Fused.B043K0.unit :=
  .fused Fused.B043K0.paid (by decide +kernel)

theorem certified3 : Prior.Packets.Certified Fused.B045K0.unit :=
  .fused Fused.B045K0.paid (by decide +kernel)

theorem certified4 : Prior.Packets.Certified Fused.B045K3.unit :=
  .fused Fused.B045K3.paid (by decide +kernel)

theorem certified5 : Prior.Packets.Certified Fused.B045K6.unit :=
  .fused Fused.B045K6.paid (by decide +kernel)

theorem certified6 : Prior.Packets.Certified Fused.B047K6.unit :=
  .fused Fused.B047K6.paid (by decide +kernel)

theorem certified7 : Prior.Packets.Certified Fused.B048K5.unit :=
  .fused Fused.B048K5.paid (by decide +kernel)

noncomputable def inputs : List Packet := [Fused.B041K4.unit, Fused.B042K1.unit, Fused.B043K0.unit, Fused.B045K0.unit, Fused.B045K3.unit, Fused.B045K6.unit, Fused.B047K6.unit, Fused.B048K5.unit]
noncomputable def blocks := Prior.Packets.blocks inputs
theorem accepted : Prior.Packets.Accepted inputs := (Prior.Packets.insert certified0 (Prior.Packets.insert certified1 (Prior.Packets.insert certified2 (Prior.Packets.insert certified3 (Prior.Packets.insert certified4 (Prior.Packets.insert certified5 (Prior.Packets.insert certified6 (Prior.Packets.insert certified7 Prior.Packets.empty))))))))
theorem count : (ids Fused.B041K4.batches).length +
    (ids Fused.B042K1.batches).length +
    (ids Fused.B043K0.batches).length +
    (ids Fused.B045K0.batches).length +
    (ids Fused.B045K3.batches).length +
    (ids Fused.B045K6.batches).length +
    (ids Fused.B047K6.batches).length +
    (ids Fused.B048K5.batches).length = 29623 := by
  rw [Fused.B041K4.count, Fused.B042K1.count, Fused.B043K0.count, Fused.B045K0.count, Fused.B045K3.count, Fused.B045K6.count, Fused.B047K6.count, Fused.B048K5.count]
theorem reused : (Prior.Catalog.slots Fused.B041K4.params.b).length +
    (Prior.Catalog.slots Fused.B042K1.params.b).length +
    (Prior.Catalog.slots Fused.B043K0.params.b).length +
    (Prior.Catalog.slots Fused.B045K0.params.b).length +
    (Prior.Catalog.slots Fused.B045K3.params.b).length +
    (Prior.Catalog.slots Fused.B045K6.params.b).length +
    (Prior.Catalog.slots Fused.B047K6.params.b).length +
    (Prior.Catalog.slots Fused.B048K5.params.b).length = 63 := by decide +kernel
#print axioms accepted
#print axioms count
#print axioms reused
end Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.PriorB041K4B042K1B043K0B045K0B045K3B045K6B047K6B048K5
