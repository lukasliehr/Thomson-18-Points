import T18.PriorPackets
import T18.OrderedJobs.B026K4.Result
import T18.OrderedJobs.B026K6.Result
import T18.OrderedJobs.B026K7.Result
import T18.OrderedJobs.B028K4.Result
import T18.OrderedJobs.B029K0.Result
import T18.OrderedJobs.B029K1.Result
import T18.OrderedJobs.B031K0.Result
import T18.OrderedJobs.B031K1.Result

/-! Every tag-ten slot is marked by a fresh packet or a previous exclusion. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.PriorB026K4B026K6B026K7B028K4B029K0B029K1B031K0B031K1
set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 80000000

theorem certified0 : Prior.Packets.Certified Fused.B026K4.unit :=
  .fused Fused.B026K4.paid (by decide +kernel)

theorem certified1 : Prior.Packets.Certified Fused.B026K6.unit :=
  .fused Fused.B026K6.paid (by decide +kernel)

theorem certified2 : Prior.Packets.Certified Fused.B026K7.unit :=
  .fused Fused.B026K7.paid (by decide +kernel)

theorem certified3 : Prior.Packets.Certified Fused.B028K4.unit :=
  .fused Fused.B028K4.paid (by decide +kernel)

theorem certified4 : Prior.Packets.Certified Fused.B029K0.unit :=
  .fused Fused.B029K0.paid (by decide +kernel)

theorem certified5 : Prior.Packets.Certified Fused.B029K1.unit :=
  .fused Fused.B029K1.paid (by decide +kernel)

theorem certified6 : Prior.Packets.Certified Fused.B031K0.unit :=
  .fused Fused.B031K0.paid (by decide +kernel)

theorem certified7 : Prior.Packets.Certified Fused.B031K1.unit :=
  .fused Fused.B031K1.paid (by decide +kernel)

noncomputable def inputs : List Packet := [Fused.B026K4.unit, Fused.B026K6.unit, Fused.B026K7.unit, Fused.B028K4.unit, Fused.B029K0.unit, Fused.B029K1.unit, Fused.B031K0.unit, Fused.B031K1.unit]
noncomputable def blocks := Prior.Packets.blocks inputs
theorem accepted : Prior.Packets.Accepted inputs := (Prior.Packets.insert certified0 (Prior.Packets.insert certified1 (Prior.Packets.insert certified2 (Prior.Packets.insert certified3 (Prior.Packets.insert certified4 (Prior.Packets.insert certified5 (Prior.Packets.insert certified6 (Prior.Packets.insert certified7 Prior.Packets.empty))))))))
theorem count : (ids Fused.B026K4.batches).length +
    (ids Fused.B026K6.batches).length +
    (ids Fused.B026K7.batches).length +
    (ids Fused.B028K4.batches).length +
    (ids Fused.B029K0.batches).length +
    (ids Fused.B029K1.batches).length +
    (ids Fused.B031K0.batches).length +
    (ids Fused.B031K1.batches).length = 28753 := by
  rw [Fused.B026K4.count, Fused.B026K6.count, Fused.B026K7.count, Fused.B028K4.count, Fused.B029K0.count, Fused.B029K1.count, Fused.B031K0.count, Fused.B031K1.count]
theorem reused : (Prior.Catalog.slots Fused.B026K4.params.b).length +
    (Prior.Catalog.slots Fused.B026K6.params.b).length +
    (Prior.Catalog.slots Fused.B026K7.params.b).length +
    (Prior.Catalog.slots Fused.B028K4.params.b).length +
    (Prior.Catalog.slots Fused.B029K0.params.b).length +
    (Prior.Catalog.slots Fused.B029K1.params.b).length +
    (Prior.Catalog.slots Fused.B031K0.params.b).length +
    (Prior.Catalog.slots Fused.B031K1.params.b).length = 638 := by decide +kernel
#print axioms accepted
#print axioms count
#print axioms reused
end Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.PriorB026K4B026K6B026K7B028K4B029K0B029K1B031K0B031K1
