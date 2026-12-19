import T18.DeleteAligned
import T18.DeleteForestFront8192

/-! Coverage of the first 8192 verified discovery positions. -/

noncomputable section
namespace Thomson18.Deletion.Images.Complete8192
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window words)

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 8000000

theorem residual : Forest.Front8192.rest = Funded.Ordered.input.take 4 := by decide +kernel

theorem completed : Done Whole.census Forest.Front8192.rest :=
  have sub : Funded.Ordered.input.take 4 ⊆ Funded.Ordered.input := List.take_subset 4 _
  have done : Done Whole.census (Funded.Ordered.input.take 4) := fun g hg => Catalog.complete g (sub hg)
  residual.symm ▸ done

theorem traversal {tail : List Graph}
    (generated : Generation.Priority.Reached 18 (Forest.Front8192.keys ++ tail))
    (other : Refine.Walks Whole.census (Funded.Ordered.remaining tail)) :
    Cover.Traversal Whole.census :=
  finish_prefix Forest.Front8192.covered completed generated other

structure Checks (bank : Bank) : Prop where
  good : bank.good = true
  p2048 : words bank 2048 Forest.Front2048.words 0 = true
  p3072 : words bank 3072 Forest.Front3072.words 2048 = true
  p4096 : words bank 4096 Forest.Prefix.words 3072 = true
  p6144 : words bank 6144 Forest.Front6144.words 4096 = true
  p8192 : words bank 8192 Forest.Front8192.words 6144 = true

theorem aligned {bank : Bank} (h : Checks bank) : Window bank 0 8192 Forest.Front8192.keys :=
  have w2048 := interval Forest.Front2048.words h.good h.p2048
  have w3072 := interval Forest.Front3072.words h.good h.p3072
  have w4096 := interval Forest.Prefix.words h.good h.p4096
  have w6144 := interval Forest.Front6144.words h.good h.p6144
  have w8192 := interval Forest.Front8192.words h.good h.p8192
  ((((w2048.concat w3072).concat w4096).concat w6144).concat w8192)

theorem bank_eq {bank : Bank} (h : Checks bank) :
    bank.list.map plain = Forest.Front8192.keys ++ (bank.list.map plain).drop 8192 :=
  (aligned h).prefix

theorem bank_traversal {bank : Bank} (h : Checks bank)
    (generated : Generation.Priority.Reached 18 (bank.list.map plain))
    (other : Refine.Walks Whole.census
      (Funded.Ordered.remaining ((bank.list.map plain).drop 8192))) :
    Cover.Traversal Whole.census :=
  from_bank (aligned h) Forest.Front8192.covered completed generated other

#print axioms residual
#print axioms completed
#print axioms traversal
#print axioms bank_eq
#print axioms bank_traversal
end Thomson18.Deletion.Images.Complete8192
