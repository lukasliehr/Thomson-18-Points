import T18.PriorPackets
import T18.OrderedJobs.B078K4.Result
import T18.OrderedJobs.B078K6.Result
import T18.OrderedJobs.B079K0.Result
import T18.OrderedJobs.B079K6.Result
import T18.OrderedJobs.B080K0.Result
import T18.OrderedJobs.B080K3.Result
import T18.OrderedJobs.B080K6.Result
import T18.OrderedJobs.B082K1.Result

/-! Every tag-ten slot is marked by a fresh packet or a previous exclusion. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.PriorB078K4B078K6B079K0B079K6B080K0B080K3B080K6B082K1
set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 80000000

theorem certified0 : Prior.Packets.Certified Fused.B078K4.unit :=
  .fused Fused.B078K4.paid (by decide +kernel)

theorem certified1 : Prior.Packets.Certified Fused.B078K6.unit :=
  .fused Fused.B078K6.paid (by decide +kernel)

theorem certified2 : Prior.Packets.Certified Fused.B079K0.unit :=
  .fused Fused.B079K0.paid (by decide +kernel)

theorem certified3 : Prior.Packets.Certified Fused.B079K6.unit :=
  .fused Fused.B079K6.paid (by decide +kernel)

theorem certified4 : Prior.Packets.Certified Fused.B080K0.unit :=
  .fused Fused.B080K0.paid (by decide +kernel)

theorem certified5 : Prior.Packets.Certified Fused.B080K3.unit :=
  .fused Fused.B080K3.paid (by decide +kernel)

theorem certified6 : Prior.Packets.Certified Fused.B080K6.unit :=
  .fused Fused.B080K6.paid (by decide +kernel)

theorem certified7 : Prior.Packets.Certified Fused.B082K1.unit :=
  .fused Fused.B082K1.paid (by decide +kernel)

noncomputable def inputs : List Packet := [Fused.B078K4.unit, Fused.B078K6.unit, Fused.B079K0.unit, Fused.B079K6.unit, Fused.B080K0.unit, Fused.B080K3.unit, Fused.B080K6.unit, Fused.B082K1.unit]
noncomputable def blocks := Prior.Packets.blocks inputs
theorem accepted : Prior.Packets.Accepted inputs := (Prior.Packets.insert certified0 (Prior.Packets.insert certified1 (Prior.Packets.insert certified2 (Prior.Packets.insert certified3 (Prior.Packets.insert certified4 (Prior.Packets.insert certified5 (Prior.Packets.insert certified6 (Prior.Packets.insert certified7 Prior.Packets.empty))))))))
theorem count : (ids Fused.B078K4.batches).length +
    (ids Fused.B078K6.batches).length +
    (ids Fused.B079K0.batches).length +
    (ids Fused.B079K6.batches).length +
    (ids Fused.B080K0.batches).length +
    (ids Fused.B080K3.batches).length +
    (ids Fused.B080K6.batches).length +
    (ids Fused.B082K1.batches).length = 28138 := by
  rw [Fused.B078K4.count, Fused.B078K6.count, Fused.B079K0.count, Fused.B079K6.count, Fused.B080K0.count, Fused.B080K3.count, Fused.B080K6.count, Fused.B082K1.count]
theorem reused : (Prior.Catalog.slots Fused.B078K4.params.b).length +
    (Prior.Catalog.slots Fused.B078K6.params.b).length +
    (Prior.Catalog.slots Fused.B079K0.params.b).length +
    (Prior.Catalog.slots Fused.B079K6.params.b).length +
    (Prior.Catalog.slots Fused.B080K0.params.b).length +
    (Prior.Catalog.slots Fused.B080K3.params.b).length +
    (Prior.Catalog.slots Fused.B080K6.params.b).length +
    (Prior.Catalog.slots Fused.B082K1.params.b).length = 63 := by decide +kernel
#print axioms accepted
#print axioms count
#print axioms reused
end Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.PriorB078K4B078K6B079K0B079K6B080K0B080K3B080K6B082K1
