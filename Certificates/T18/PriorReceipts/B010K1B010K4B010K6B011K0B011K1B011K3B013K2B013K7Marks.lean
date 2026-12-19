import T18.PriorPackets
import T18.OrderedJobs.B010K1.Result
import T18.OrderedJobs.B010K4.Result
import T18.OrderedJobs.B010K6.Result
import T18.OrderedJobs.B011K0.Result
import T18.OrderedJobs.B011K1.Result
import T18.OrderedJobs.B011K3.Result
import T18.OrderedJobs.B013K2.Result
import T18.OrderedJobs.B013K7.Result

/-! Every tag-ten slot is marked by a fresh packet or a previous exclusion. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.PriorB010K1B010K4B010K6B011K0B011K1B011K3B013K2B013K7
set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 80000000

theorem certified0 : Prior.Packets.Certified Fused.B010K1.unit :=
  .fused Fused.B010K1.paid (by decide +kernel)

theorem certified1 : Prior.Packets.Certified Fused.B010K4.unit :=
  .fused Fused.B010K4.paid (by decide +kernel)

theorem certified2 : Prior.Packets.Certified Fused.B010K6.unit :=
  .fused Fused.B010K6.paid (by decide +kernel)

theorem certified3 : Prior.Packets.Certified Fused.B011K0.unit :=
  .fused Fused.B011K0.paid (by decide +kernel)

theorem certified4 : Prior.Packets.Certified Fused.B011K1.unit :=
  .fused Fused.B011K1.paid (by decide +kernel)

theorem certified5 : Prior.Packets.Certified Fused.B011K3.unit :=
  .fused Fused.B011K3.paid (by decide +kernel)

theorem certified6 : Prior.Packets.Certified Fused.B013K2.unit :=
  .fused Fused.B013K2.paid (by decide +kernel)

theorem certified7 : Prior.Packets.Certified Fused.B013K7.unit :=
  .fused Fused.B013K7.paid (by decide +kernel)

noncomputable def inputs : List Packet := [Fused.B010K1.unit, Fused.B010K4.unit, Fused.B010K6.unit, Fused.B011K0.unit, Fused.B011K1.unit, Fused.B011K3.unit, Fused.B013K2.unit, Fused.B013K7.unit]
noncomputable def blocks := Prior.Packets.blocks inputs
theorem accepted : Prior.Packets.Accepted inputs := (Prior.Packets.insert certified0 (Prior.Packets.insert certified1 (Prior.Packets.insert certified2 (Prior.Packets.insert certified3 (Prior.Packets.insert certified4 (Prior.Packets.insert certified5 (Prior.Packets.insert certified6 (Prior.Packets.insert certified7 Prior.Packets.empty))))))))
theorem count : (ids Fused.B010K1.batches).length +
    (ids Fused.B010K4.batches).length +
    (ids Fused.B010K6.batches).length +
    (ids Fused.B011K0.batches).length +
    (ids Fused.B011K1.batches).length +
    (ids Fused.B011K3.batches).length +
    (ids Fused.B013K2.batches).length +
    (ids Fused.B013K7.batches).length = 30348 := by
  rw [Fused.B010K1.count, Fused.B010K4.count, Fused.B010K6.count, Fused.B011K0.count, Fused.B011K1.count, Fused.B011K3.count, Fused.B013K2.count, Fused.B013K7.count]
theorem reused : (Prior.Catalog.slots Fused.B010K1.params.b).length +
    (Prior.Catalog.slots Fused.B010K4.params.b).length +
    (Prior.Catalog.slots Fused.B010K6.params.b).length +
    (Prior.Catalog.slots Fused.B011K0.params.b).length +
    (Prior.Catalog.slots Fused.B011K1.params.b).length +
    (Prior.Catalog.slots Fused.B011K3.params.b).length +
    (Prior.Catalog.slots Fused.B013K2.params.b).length +
    (Prior.Catalog.slots Fused.B013K7.params.b).length = 61 := by decide +kernel
#print axioms accepted
#print axioms count
#print axioms reused
end Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.PriorB010K1B010K4B010K6B011K0B011K1B011K3B013K2B013K7
