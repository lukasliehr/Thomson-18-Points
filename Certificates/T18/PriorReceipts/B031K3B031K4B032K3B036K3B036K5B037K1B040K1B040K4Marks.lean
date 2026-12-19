import T18.PriorPackets
import T18.OrderedJobs.B031K3.Result
import T18.OrderedJobs.B031K4.Result
import T18.OrderedJobs.B032K3.Result
import T18.OrderedJobs.B036K3.Result
import T18.OrderedJobs.B036K5.Result
import T18.OrderedJobs.B037K1.Result
import T18.OrderedJobs.B040K1.Result
import T18.OrderedJobs.B040K4.Result

/-! Every tag-ten slot is marked by a fresh packet or a previous exclusion. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.PriorB031K3B031K4B032K3B036K3B036K5B037K1B040K1B040K4
set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 80000000

theorem certified0 : Prior.Packets.Certified Fused.B031K3.unit :=
  .fused Fused.B031K3.paid (by decide +kernel)

theorem certified1 : Prior.Packets.Certified Fused.B031K4.unit :=
  .fused Fused.B031K4.paid (by decide +kernel)

theorem certified2 : Prior.Packets.Certified Fused.B032K3.unit :=
  .fused Fused.B032K3.paid (by decide +kernel)

theorem certified3 : Prior.Packets.Certified Fused.B036K3.unit :=
  .fused Fused.B036K3.paid (by decide +kernel)

theorem certified4 : Prior.Packets.Certified Fused.B036K5.unit :=
  .fused Fused.B036K5.paid (by decide +kernel)

theorem certified5 : Prior.Packets.Certified Fused.B037K1.unit :=
  .fused Fused.B037K1.paid (by decide +kernel)

theorem certified6 : Prior.Packets.Certified Fused.B040K1.unit :=
  .fused Fused.B040K1.paid (by decide +kernel)

theorem certified7 : Prior.Packets.Certified Fused.B040K4.unit :=
  .fused Fused.B040K4.paid (by decide +kernel)

noncomputable def inputs : List Packet := [Fused.B031K3.unit, Fused.B031K4.unit, Fused.B032K3.unit, Fused.B036K3.unit, Fused.B036K5.unit, Fused.B037K1.unit, Fused.B040K1.unit, Fused.B040K4.unit]
noncomputable def blocks := Prior.Packets.blocks inputs
theorem accepted : Prior.Packets.Accepted inputs := (Prior.Packets.insert certified0 (Prior.Packets.insert certified1 (Prior.Packets.insert certified2 (Prior.Packets.insert certified3 (Prior.Packets.insert certified4 (Prior.Packets.insert certified5 (Prior.Packets.insert certified6 (Prior.Packets.insert certified7 Prior.Packets.empty))))))))
theorem count : (ids Fused.B031K3.batches).length +
    (ids Fused.B031K4.batches).length +
    (ids Fused.B032K3.batches).length +
    (ids Fused.B036K3.batches).length +
    (ids Fused.B036K5.batches).length +
    (ids Fused.B037K1.batches).length +
    (ids Fused.B040K1.batches).length +
    (ids Fused.B040K4.batches).length = 28979 := by
  rw [Fused.B031K3.count, Fused.B031K4.count, Fused.B032K3.count, Fused.B036K3.count, Fused.B036K5.count, Fused.B037K1.count, Fused.B040K1.count, Fused.B040K4.count]
theorem reused : (Prior.Catalog.slots Fused.B031K3.params.b).length +
    (Prior.Catalog.slots Fused.B031K4.params.b).length +
    (Prior.Catalog.slots Fused.B032K3.params.b).length +
    (Prior.Catalog.slots Fused.B036K3.params.b).length +
    (Prior.Catalog.slots Fused.B036K5.params.b).length +
    (Prior.Catalog.slots Fused.B037K1.params.b).length +
    (Prior.Catalog.slots Fused.B040K1.params.b).length +
    (Prior.Catalog.slots Fused.B040K4.params.b).length = 60 := by decide +kernel
#print axioms accepted
#print axioms count
#print axioms reused
end Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.PriorB031K3B031K4B032K3B036K3B036K5B037K1B040K1B040K4
