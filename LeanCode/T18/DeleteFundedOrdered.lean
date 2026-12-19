import T18.DeleteFundedTrial
import CAPNumeral.Hex

/-! A compact list of 34 unresolved keys in order of discovery.
Two existing columns suffice to settle 26 complete subtrees. -/
noncomputable section
open CAP CAP.Enum
namespace Thomson18.Deletion.Funded.Ordered

set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
set_option profiler.threshold 5

def input := (List.range 34).map (slot 156 (hex% "415430a321110500a80a006b80516810fc4f410415430a321110500a80a006b8051e810fc4f010415430a221110500a80a006b80516812fc4f410415430a221110500a80a006b8051e812fc4f010415430a221110520a80a006b80516812bc4f4107190502120108400a40ac0545532aa4f4012d487994502020100400a40ac0545532aa5aa81554079d4502020100400a40ac0545532aa1aa81554079d0502020100400a40ac0545532aa1aa855540719050a021100420a00ac0545532aad5084aa88719450a021100420a00ac0545532aad4084aa88719450a021100420a00ac0545532aad4284aa0879d0502020100420a00ac0545532aa9aa85550079d4502020100400a00ac0545532aa9aa815540719c50a021100420a00ac0545512aadc080aa88719c50a021100420a00ac0545512aad4284aa08799c50a021100420a00ac0545512aad8080aa8879d8502020100420a00ac0545512aa9aa8555007198502120108420a40a40545552aa45505a9087198502120108400a40a40545552aa4f8011d487198502021108420a40a40545552aa4d401ae087998502020108400a40a40545552aa5aa0555407198502021108420a40a40545552aa4aa0556087998502020100420a40a40545552aa5aa8555007198502021100420a40a40545552aa4aa855488719850a021100420a40a40545552aa4aa85508871d8502020100420a40a40545552aa1aa85d500719850a021100420a40a40545552aa0aa85d0885190702320108440a40ac0541536a845405a5485190702320108440a40ac0541536a845505a1485190702320108400a40ac0541536aa45505a14859d0502220100420a40ac0541536aa1aa85550079d4502220100400a00ac0541532aa9aa81554079d4702220100400a00ac0541532aa92a815540"))

def part0 := Forest.selected 0x47 input

set_option profiler true in
#count_heartbeats in
theorem hit0 : allList (check 7) part0 = true := by decide +kernel

def part1 := Forest.selected 0xf80 input

set_option profiler true in
#count_heartbeats in
theorem hit1 : allList (check 7) part1 = true := by decide +kernel

def part2 := Forest.selected 0x7000 input

set_option profiler true in
#count_heartbeats in
theorem hit2 : allList (check 7) part2 = true := by decide +kernel

def part3 := Forest.selected 0x4e8000 input

set_option profiler true in
#count_heartbeats in
theorem hit3 : allList (check 7) part3 = true := by decide +kernel

def part4 := Forest.selected 0x19800000 input

set_option profiler true in
#count_heartbeats in
theorem hit4 : allList (check 7) part4 = true := by decide +kernel

def part5 := Forest.selected 0x3a0000000 input

set_option profiler true in
#count_heartbeats in
theorem hit5 : allList (check 7) part5 = true := by decide +kernel

def part6 := Forest.selected 0x40000000 input

set_option profiler true in
#count_heartbeats in
theorem hit6 : allList (check 8) part6 = true := by decide +kernel

def extra := ((part0 ++ (part1 ++ part2)) ++ ((part3 ++ part4) ++ (part5 ++ part6)))
def keys := Trial.keys ++ extra

theorem paid : Paid keys := Trial.paid.append (((paid_of_check hit0).append ((paid_of_check hit1).append (paid_of_check hit2))).append (((paid_of_check hit3).append (paid_of_check hit4)).append ((paid_of_check hit5).append (paid_of_check hit6))))

theorem count : input.length = 34 ∧ extra.length = 26 ∧
    (Forest.without keys input).length = 8 ∧
    (Trial.previous ++ extra).length = 186 ∧ (Trial.previous ++ extra).Nodup :=
  by decide +kernel

def remaining (roots : List Graph) := Forest.Trial.remaining (Forest.without keys roots)

theorem traversal {a b tail : List Graph} {xs : List Whole.Block}
    (h : Forest.Reduction a b)
    (gen : Generation.Priority.Reached 18 (a++tail))
    (walk : Refine.Walks xs (remaining (b++tail))) : Cover.Traversal xs :=
  have id : Forest.Reduction tail tail := fun _ hg => Or.inr hg
  paid.traversal (h.append id) gen walk

#print axioms count
#print axioms paid
#print axioms traversal
end Thomson18.Deletion.Funded.Ordered
