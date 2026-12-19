import T18.PriorPackets
import T18.Prior067Catalog
import T18.OrderedJobs.B067K2.Result

/-! Earlier tickets plus the fresh ordinary proof cover every tag-10
slot of 18-hist5-00026. Both lists refer to the actual census block. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.B067K2
set_option Elab.async false
set_option maxHeartbeats 65000000
set_option maxRecDepth 65000

noncomputable def params := Fused.B067K2.params
noncomputable def packet := Fused.B067K2.unit

theorem freshCount : (ids packet.batches).length = 3180 := Fused.B067K2.count

theorem oldCount : (Prior.Catalog.slots params.b).length = 332 :=
  (congrArg List.length Prior.B067K2.selected).trans Prior.B067K2.earlier

theorem count : (Prior.Packets.combined packet).length = 3512 := by
  change (ids packet.batches ++ Prior.Catalog.slots params.b).length = 3512
  rw [List.length_append,freshCount,oldCount]

theorem marks : Prior.Packets.markedAll packet = true := by decide +kernel

theorem closed : Prior.Packets.Certified packet :=
  .fused Fused.B067K2.paid marks

theorem accepted : Prior.Packets.Accepted [packet] :=
  Prior.Packets.insert closed Prior.Packets.empty

#print axioms count
#print axioms marks
#print axioms closed
end Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.B067K2
