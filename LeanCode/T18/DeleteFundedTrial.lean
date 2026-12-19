import T18.DeleteFunded

/-! One existing column for every target in a selected subtree. -/

noncomputable section
open CAP.Enum
namespace Thomson18.Deletion.Funded

def Paid (keys : List Graph) := ∀ g ∈ keys, ∃ j : Fin 9, check j g = true

theorem Paid.append {a b : List Graph} (left : Paid a) (right : Paid b) :
    Paid (a++b) :=
  fun g hg => (List.mem_append.mp hg).elim (left g) (right g)

theorem paid_of_check {a : List Graph} {j : Fin 9} (h : allList (check j) a = true) : Paid a :=
  fun g hg => ⟨j,(allList_iff _ _).mp h g hg⟩

open scoped Classical in
theorem Paid.traversal {a b keys : List Graph} {xs : List Whole.Block}
    (paid : Paid keys) (reduction : Forest.Reduction a b)
    (gen : Generation.Priority.Reached 18 a)
    (walk : Refine.Walks xs (Forest.Trial.remaining (Forest.without keys b))) :
    Cover.Traversal xs :=
  fun _ A n hs hn path env bound =>
    if cut : Cover.CutPair A.edge then .inr (.inr cut)
    else
      have ⟨B,seed,pref⟩ := Refine.restart hs hn path env
      have conn := Generation.linked_of_no_cut seed.sphere.toRegular pref.original cut
      have ⟨g,hg,p,read⟩ := Generation.Priority.root gen seed conn
      have goal : Debt.Goal B 5 := ⟨A,n,hn,pref.original,env⟩
      have live : ¬Forest.Dead g := fun no => no B p read goal
      have atB := (reduction g hg).resolve_left live
      if fresh : g ∈ keys then
        have ⟨j,h⟩ := paid g fresh
        Or.inl (sound (col := j) h read pref hn env bound)
      else
        have present : g ∈ Forest.without keys b :=
          List.mem_filter.mpr ⟨atB,by simp [fresh]⟩
        have keep := (Forest.Trial.closed.skip _ g present).resolve_left live
        have table := Forest.restore_all (a := Forest.without Forest.Trial.roots
          (Forest.without keys b)) walk
        Refine.resolve read (table g keep) seed hn pref env bound

namespace Trial

set_option maxHeartbeats 10000000
set_option maxRecDepth 16000
set_option Elab.async false
set_option profiler.threshold 10

def part0 := Forest.selected 0x128201000000400 Strip.Pilot.rest

set_option profiler true in
#count_heartbeats in
theorem accepted0 : allList (check 7) part0 = true := by decide +kernel

def part1 := Forest.selected 0x4000010000004 Strip.Pilot.rest

set_option profiler true in
#count_heartbeats in
theorem accepted1 : allList (check 7) part1 = true := by decide +kernel

def part2 := Forest.selected 0x2000000000000 Strip.Pilot.rest

set_option profiler true in
#count_heartbeats in
theorem accepted2 : allList (check 7) part2 = true := by decide +kernel

def part3 := Forest.selected 0x40 Strip.Pilot.rest

set_option profiler true in
#count_heartbeats in
theorem accepted3 : allList (check 7) part3 = true := by decide +kernel

def keys := (part0 ++ part1) ++ (part2 ++ part3)

theorem paid : Paid keys :=
  ((paid_of_check accepted0).append (paid_of_check accepted1)).append
    ((paid_of_check accepted2).append (paid_of_check accepted3))

def previous := Forest.Trial.prior ++ Forest.Trial.roots ++ keys

theorem counts : keys.length = 11 ∧ previous.length = 160 ∧ previous.Nodup ∧
    (Forest.without keys (Forest.without Forest.Trial.roots Strip.Pilot.rest)).length = 4 :=
  by decide +kernel

def remaining (roots : List Graph) := Forest.Trial.remaining (Forest.without keys roots)

theorem traversal {roots : List Graph} {xs : List Whole.Block}
    (gen : Generation.Priority.Reached 18 roots)
    (walk : Refine.Walks xs (remaining roots)) :
    Cover.Traversal xs :=
  paid.traversal (a := roots) (b := roots) (fun _ h => Or.inr h) gen walk

#print axioms accepted0
#print axioms paid
#print axioms counts
#print axioms traversal
end Trial
end Thomson18.Deletion.Funded
