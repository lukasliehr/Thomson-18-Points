import T18.PriorPackets
import T18.OrderedJobs.B016K2.Result
import T18.OrderedJobs.B016K7.Result
import T18.OrderedJobs.B017K1.Result
import T18.OrderedJobs.B017K3.Result
import T18.OrderedJobs.B018K0.Result
import T18.OrderedJobs.B018K1.Result
import T18.OrderedJobs.B018K3.Result
import T18.OrderedJobs.B018K7.Result

/-! Every tag-ten slot is marked by a fresh packet or a previous exclusion. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.PriorB016K2B016K7B017K1B017K3B018K0B018K1B018K3B018K7
set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 80000000

theorem certified0 : Prior.Packets.Certified Fused.B016K2.unit :=
  .fused Fused.B016K2.paid (by decide +kernel)

theorem certified1 : Prior.Packets.Certified Fused.B016K7.unit :=
  .fused Fused.B016K7.paid (by decide +kernel)

theorem certified2 : Prior.Packets.Certified Fused.B017K1.unit :=
  .fused Fused.B017K1.paid (by decide +kernel)

theorem certified3 : Prior.Packets.Certified Fused.B017K3.unit :=
  .fused Fused.B017K3.paid (by decide +kernel)

theorem certified4 : Prior.Packets.Certified Fused.B018K0.unit :=
  .fused Fused.B018K0.paid (by decide +kernel)

theorem certified5 : Prior.Packets.Certified Fused.B018K1.unit :=
  .fused Fused.B018K1.paid (by decide +kernel)

theorem certified6 : Prior.Packets.Certified Fused.B018K3.unit :=
  .fused Fused.B018K3.paid (by decide +kernel)

theorem certified7 : Prior.Packets.Certified Fused.B018K7.unit :=
  .fused Fused.B018K7.paid (by decide +kernel)

noncomputable def inputs : List Packet := [Fused.B016K2.unit, Fused.B016K7.unit, Fused.B017K1.unit, Fused.B017K3.unit, Fused.B018K0.unit, Fused.B018K1.unit, Fused.B018K3.unit, Fused.B018K7.unit]
noncomputable def blocks := Prior.Packets.blocks inputs
theorem accepted : Prior.Packets.Accepted inputs := (Prior.Packets.insert certified0 (Prior.Packets.insert certified1 (Prior.Packets.insert certified2 (Prior.Packets.insert certified3 (Prior.Packets.insert certified4 (Prior.Packets.insert certified5 (Prior.Packets.insert certified6 (Prior.Packets.insert certified7 Prior.Packets.empty))))))))
theorem count : (ids Fused.B016K2.batches).length +
    (ids Fused.B016K7.batches).length +
    (ids Fused.B017K1.batches).length +
    (ids Fused.B017K3.batches).length +
    (ids Fused.B018K0.batches).length +
    (ids Fused.B018K1.batches).length +
    (ids Fused.B018K3.batches).length +
    (ids Fused.B018K7.batches).length = 30158 := by
  rw [Fused.B016K2.count, Fused.B016K7.count, Fused.B017K1.count, Fused.B017K3.count, Fused.B018K0.count, Fused.B018K1.count, Fused.B018K3.count, Fused.B018K7.count]
theorem reused : (Prior.Catalog.slots Fused.B016K2.params.b).length +
    (Prior.Catalog.slots Fused.B016K7.params.b).length +
    (Prior.Catalog.slots Fused.B017K1.params.b).length +
    (Prior.Catalog.slots Fused.B017K3.params.b).length +
    (Prior.Catalog.slots Fused.B018K0.params.b).length +
    (Prior.Catalog.slots Fused.B018K1.params.b).length +
    (Prior.Catalog.slots Fused.B018K3.params.b).length +
    (Prior.Catalog.slots Fused.B018K7.params.b).length = 63 := by decide +kernel
#print axioms accepted
#print axioms count
#print axioms reused
end Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.PriorB016K2B016K7B017K1B017K3B018K0B018K1B018K3B018K7
