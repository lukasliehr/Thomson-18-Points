import T18.DeleteSecondVisits
import T18.DeleteAligned
import T18.DeleteForestFront21504

/-! Coverage of the first 21504 verified discovery positions. -/

noncomputable section
namespace Thomson18.Deletion.Images.Complete21504
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window words)

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 8000000

theorem residual : Forest.Front21504.rest = Second.combined.take 47 := by decide +kernel

theorem completed : Done Whole.census Forest.Front21504.rest :=
  have sub : Second.combined.take 47 ⊆ Second.combined := List.take_subset 47 _
  have done : Done Whole.census (Second.combined.take 47) := fun g hg => Second.all_done g (sub hg)
  residual.symm ▸ done

theorem traversal {tail : List Graph}
    (generated : Generation.Priority.Reached 18 (Forest.Front21504.keys ++ tail))
    (other : Refine.Walks Whole.census (Funded.Ordered.remaining tail)) :
    Cover.Traversal Whole.census :=
  finish_prefix Forest.Front21504.covered completed generated other

structure Checks (bank : Bank) : Prop where
  good : bank.good = true
  p2048 : words bank 2048 Forest.Front2048.words 0 = true
  p3072 : words bank 3072 Forest.Front3072.words 2048 = true
  p4096 : words bank 4096 Forest.Prefix.words 3072 = true
  p6144 : words bank 6144 Forest.Front6144.words 4096 = true
  p8192 : words bank 8192 Forest.Front8192.words 6144 = true
  p10240 : words bank 10240 Forest.Front10240.words 8192 = true
  p12288 : words bank 12288 Forest.Front12288.words 10240 = true
  p14336 : words bank 14336 Forest.Front14336.words 12288 = true
  p16384 : words bank 16384 Forest.Front16384.words 14336 = true
  p18432 : words bank 18432 Forest.Front18432.words 16384 = true
  p19968 : words bank 19968 Forest.Front19968.words 18432 = true
  p21504 : words bank 21504 Forest.Front21504.words 19968 = true

theorem aligned {bank : Bank} (h : Checks bank) : Window bank 0 21504 Forest.Front21504.keys :=
  have w2048 := interval Forest.Front2048.words h.good h.p2048
  have w3072 := interval Forest.Front3072.words h.good h.p3072
  have w4096 := interval Forest.Prefix.words h.good h.p4096
  have w6144 := interval Forest.Front6144.words h.good h.p6144
  have w8192 := interval Forest.Front8192.words h.good h.p8192
  have w10240 := interval Forest.Front10240.words h.good h.p10240
  have w12288 := interval Forest.Front12288.words h.good h.p12288
  have w14336 := interval Forest.Front14336.words h.good h.p14336
  have w16384 := interval Forest.Front16384.words h.good h.p16384
  have w18432 := interval Forest.Front18432.words h.good h.p18432
  have w19968 := interval Forest.Front19968.words h.good h.p19968
  have w21504 := interval Forest.Front21504.words h.good h.p21504
  (((((((((((w2048.concat w3072).concat w4096).concat w6144).concat w8192).concat w10240).concat w12288).concat w14336).concat w16384).concat w18432).concat w19968).concat w21504)

theorem bank_eq {bank : Bank} (h : Checks bank) :
    bank.list.map plain = Forest.Front21504.keys ++ (bank.list.map plain).drop 21504 :=
  (aligned h).prefix

theorem bank_traversal {bank : Bank} (h : Checks bank)
    (generated : Generation.Priority.Reached 18 (bank.list.map plain))
    (other : Refine.Walks Whole.census
      (Funded.Ordered.remaining ((bank.list.map plain).drop 21504))) :
    Cover.Traversal Whole.census :=
  from_bank (aligned h) Forest.Front21504.covered completed generated other

#print axioms residual
#print axioms completed
#print axioms traversal
#print axioms bank_eq
#print axioms bank_traversal
end Thomson18.Deletion.Images.Complete21504
