import T18.PriorPackets
import T18.OrderedJobs.B019K3.Result
import T18.OrderedJobs.B019K6.Result
import T18.OrderedJobs.B020K4.Result
import T18.OrderedJobs.B024K0.Result
import T18.OrderedJobs.B024K7.Result
import T18.OrderedJobs.B025K3.Result
import T18.OrderedJobs.B025K7.Result
import T18.OrderedJobs.B026K0.Result

/-! Every tag-ten slot is marked by a fresh packet or a previous exclusion. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.PriorB019K3B019K6B020K4B024K0B024K7B025K3B025K7B026K0
set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 80000000

theorem certified0 : Prior.Packets.Certified Fused.B019K3.unit :=
  .fused Fused.B019K3.paid (by decide +kernel)

theorem certified1 : Prior.Packets.Certified Fused.B019K6.unit :=
  .fused Fused.B019K6.paid (by decide +kernel)

theorem certified2 : Prior.Packets.Certified Fused.B020K4.unit :=
  .fused Fused.B020K4.paid (by decide +kernel)

theorem certified3 : Prior.Packets.Certified Fused.B024K0.unit :=
  .fused Fused.B024K0.paid (by decide +kernel)

theorem certified4 : Prior.Packets.Certified Fused.B024K7.unit :=
  .fused Fused.B024K7.paid (by decide +kernel)

theorem certified5 : Prior.Packets.Certified Fused.B025K3.unit :=
  .fused Fused.B025K3.paid (by decide +kernel)

theorem certified6 : Prior.Packets.Certified Fused.B025K7.unit :=
  .fused Fused.B025K7.paid (by decide +kernel)

theorem certified7 : Prior.Packets.Certified Fused.B026K0.unit :=
  .fused Fused.B026K0.paid (by decide +kernel)

noncomputable def inputs : List Packet := [Fused.B019K3.unit, Fused.B019K6.unit, Fused.B020K4.unit, Fused.B024K0.unit, Fused.B024K7.unit, Fused.B025K3.unit, Fused.B025K7.unit, Fused.B026K0.unit]
noncomputable def blocks := Prior.Packets.blocks inputs
theorem accepted : Prior.Packets.Accepted inputs := (Prior.Packets.insert certified0 (Prior.Packets.insert certified1 (Prior.Packets.insert certified2 (Prior.Packets.insert certified3 (Prior.Packets.insert certified4 (Prior.Packets.insert certified5 (Prior.Packets.insert certified6 (Prior.Packets.insert certified7 Prior.Packets.empty))))))))
theorem count : (ids Fused.B019K3.batches).length +
    (ids Fused.B019K6.batches).length +
    (ids Fused.B020K4.batches).length +
    (ids Fused.B024K0.batches).length +
    (ids Fused.B024K7.batches).length +
    (ids Fused.B025K3.batches).length +
    (ids Fused.B025K7.batches).length +
    (ids Fused.B026K0.batches).length = 30256 := by
  rw [Fused.B019K3.count, Fused.B019K6.count, Fused.B020K4.count, Fused.B024K0.count, Fused.B024K7.count, Fused.B025K3.count, Fused.B025K7.count, Fused.B026K0.count]
theorem reused : (Prior.Catalog.slots Fused.B019K3.params.b).length +
    (Prior.Catalog.slots Fused.B019K6.params.b).length +
    (Prior.Catalog.slots Fused.B020K4.params.b).length +
    (Prior.Catalog.slots Fused.B024K0.params.b).length +
    (Prior.Catalog.slots Fused.B024K7.params.b).length +
    (Prior.Catalog.slots Fused.B025K3.params.b).length +
    (Prior.Catalog.slots Fused.B025K7.params.b).length +
    (Prior.Catalog.slots Fused.B026K0.params.b).length = 136 := by decide +kernel
#print axioms accepted
#print axioms count
#print axioms reused
end Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.PriorB019K3B019K6B020K4B024K0B024K7B025K3B025K7B026K0
