import T18.PriorPackets
import T18.OrderedJobs.B049K0.Result
import T18.OrderedJobs.B049K2.Result
import T18.OrderedJobs.B052K5.Result
import T18.OrderedJobs.B052K7.Result
import T18.OrderedJobs.B053K1.Result
import T18.OrderedJobs.B053K7.Result
import T18.OrderedJobs.B056K6.Result
import T18.OrderedJobs.B064K0.Result

/-! Every tag-ten slot is marked by a fresh packet or a previous exclusion. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.PriorB049K0B049K2B052K5B052K7B053K1B053K7B056K6B064K0
set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 80000000

theorem certified0 : Prior.Packets.Certified Fused.B049K0.unit :=
  .fused Fused.B049K0.paid (by decide +kernel)

theorem certified1 : Prior.Packets.Certified Fused.B049K2.unit :=
  .fused Fused.B049K2.paid (by decide +kernel)

theorem certified2 : Prior.Packets.Certified Fused.B052K5.unit :=
  .fused Fused.B052K5.paid (by decide +kernel)

theorem certified3 : Prior.Packets.Certified Fused.B052K7.unit :=
  .fused Fused.B052K7.paid (by decide +kernel)

theorem certified4 : Prior.Packets.Certified Fused.B053K1.unit :=
  .fused Fused.B053K1.paid (by decide +kernel)

theorem certified5 : Prior.Packets.Certified Fused.B053K7.unit :=
  .fused Fused.B053K7.paid (by decide +kernel)

theorem certified6 : Prior.Packets.Certified Fused.B056K6.unit :=
  .fused Fused.B056K6.paid (by decide +kernel)

theorem certified7 : Prior.Packets.Certified Fused.B064K0.unit :=
  .fused Fused.B064K0.paid (by decide +kernel)

noncomputable def inputs : List Packet := [Fused.B049K0.unit, Fused.B049K2.unit, Fused.B052K5.unit, Fused.B052K7.unit, Fused.B053K1.unit, Fused.B053K7.unit, Fused.B056K6.unit, Fused.B064K0.unit]
noncomputable def blocks := Prior.Packets.blocks inputs
theorem accepted : Prior.Packets.Accepted inputs := (Prior.Packets.insert certified0 (Prior.Packets.insert certified1 (Prior.Packets.insert certified2 (Prior.Packets.insert certified3 (Prior.Packets.insert certified4 (Prior.Packets.insert certified5 (Prior.Packets.insert certified6 (Prior.Packets.insert certified7 Prior.Packets.empty))))))))
theorem count : (ids Fused.B049K0.batches).length +
    (ids Fused.B049K2.batches).length +
    (ids Fused.B052K5.batches).length +
    (ids Fused.B052K7.batches).length +
    (ids Fused.B053K1.batches).length +
    (ids Fused.B053K7.batches).length +
    (ids Fused.B056K6.batches).length +
    (ids Fused.B064K0.batches).length = 30045 := by
  rw [Fused.B049K0.count, Fused.B049K2.count, Fused.B052K5.count, Fused.B052K7.count, Fused.B053K1.count, Fused.B053K7.count, Fused.B056K6.count, Fused.B064K0.count]
theorem reused : (Prior.Catalog.slots Fused.B049K0.params.b).length +
    (Prior.Catalog.slots Fused.B049K2.params.b).length +
    (Prior.Catalog.slots Fused.B052K5.params.b).length +
    (Prior.Catalog.slots Fused.B052K7.params.b).length +
    (Prior.Catalog.slots Fused.B053K1.params.b).length +
    (Prior.Catalog.slots Fused.B053K7.params.b).length +
    (Prior.Catalog.slots Fused.B056K6.params.b).length +
    (Prior.Catalog.slots Fused.B064K0.params.b).length = 57 := by decide +kernel
#print axioms accepted
#print axioms count
#print axioms reused
end Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.PriorB049K0B049K2B052K5B052K7B053K1B053K7B056K6B064K0
