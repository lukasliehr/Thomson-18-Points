import T18.PriorPackets
import T18.OrderedJobs.B072K5.Result
import T18.OrderedJobs.B073K7.Result
import T18.OrderedJobs.B074K4.Result
import T18.OrderedJobs.B074K5.Result
import T18.OrderedJobs.B075K5.Result
import T18.OrderedJobs.B075K7.Result
import T18.OrderedJobs.B076K6.Result
import T18.OrderedJobs.B076K7.Result

/-! Every tag-ten slot is marked by a fresh packet or a previous exclusion. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.PriorB072K5B073K7B074K4B074K5B075K5B075K7B076K6B076K7
set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 80000000

theorem certified0 : Prior.Packets.Certified Fused.B072K5.unit :=
  .fused Fused.B072K5.paid (by decide +kernel)

theorem certified1 : Prior.Packets.Certified Fused.B073K7.unit :=
  .fused Fused.B073K7.paid (by decide +kernel)

theorem certified2 : Prior.Packets.Certified B074K4.unit :=
  .standard B074K4.paid (by decide +kernel)

theorem certified3 : Prior.Packets.Certified B074K5.unit :=
  .standard B074K5.paid (by decide +kernel)

theorem certified4 : Prior.Packets.Certified Fused.B075K5.unit :=
  .fused Fused.B075K5.paid (by decide +kernel)

theorem certified5 : Prior.Packets.Certified Fused.B075K7.unit :=
  .fused Fused.B075K7.paid (by decide +kernel)

theorem certified6 : Prior.Packets.Certified Fused.B076K6.unit :=
  .fused Fused.B076K6.paid (by decide +kernel)

theorem certified7 : Prior.Packets.Certified Fused.B076K7.unit :=
  .fused Fused.B076K7.paid (by decide +kernel)

noncomputable def inputs : List Packet := [Fused.B072K5.unit, Fused.B073K7.unit, B074K4.unit, B074K5.unit, Fused.B075K5.unit, Fused.B075K7.unit, Fused.B076K6.unit, Fused.B076K7.unit]
noncomputable def blocks := Prior.Packets.blocks inputs
theorem accepted : Prior.Packets.Accepted inputs := (Prior.Packets.insert certified0 (Prior.Packets.insert certified1 (Prior.Packets.insert certified2 (Prior.Packets.insert certified3 (Prior.Packets.insert certified4 (Prior.Packets.insert certified5 (Prior.Packets.insert certified6 (Prior.Packets.insert certified7 Prior.Packets.empty))))))))
theorem count : (ids Fused.B072K5.batches).length +
    (ids Fused.B073K7.batches).length +
    (ids B074K4.batches).length +
    (ids B074K5.batches).length +
    (ids Fused.B075K5.batches).length +
    (ids Fused.B075K7.batches).length +
    (ids Fused.B076K6.batches).length +
    (ids Fused.B076K7.batches).length = 28499 := by
  rw [Fused.B072K5.count, Fused.B073K7.count, B074K4.count, B074K5.count, Fused.B075K5.count, Fused.B075K7.count, Fused.B076K6.count, Fused.B076K7.count]
theorem reused : (Prior.Catalog.slots Fused.B072K5.params.b).length +
    (Prior.Catalog.slots Fused.B073K7.params.b).length +
    (Prior.Catalog.slots B074K4.params.b).length +
    (Prior.Catalog.slots B074K5.params.b).length +
    (Prior.Catalog.slots Fused.B075K5.params.b).length +
    (Prior.Catalog.slots Fused.B075K7.params.b).length +
    (Prior.Catalog.slots Fused.B076K6.params.b).length +
    (Prior.Catalog.slots Fused.B076K7.params.b).length = 55 := by decide +kernel
#print axioms accepted
#print axioms count
#print axioms reused
end Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.PriorB072K5B073K7B074K4B074K5B075K5B075K7B076K6B076K7
