import T18.DeleteCatalog

/-!
All eight formerly unresolved roots use one shared dictionary. A
membership check compares all 156 bits before a reply can be reused.
-/

noncomputable section
open CAP.Enum
namespace Thomson18.Deletion.Images.Catalog

set_option maxHeartbeats 18000000
set_option maxRecDepth 22000
set_option Elab.async false
set_option profiler.threshold 10

def roots := Forest.without Funded.Ordered.keys Funded.Ordered.input

/-- Record 7608 has just one unpriced endpoint. -/
def exampleKey : Graph := 29103083017115478782464157933596509624164786504

theorem starts : roots[0]? = some exampleKey := by decide +kernel
theorem positive : check tiny exampleKey = true := by decide +kernel
theorem absent : check ⟨0,0⟩ exampleKey = false := by decide +kernel

set_option profiler true in
#count_heartbeats in
theorem one : allList (check data) (roots.take 2) = true := by decide +kernel

set_option profiler true in
#count_heartbeats in
theorem two : allList (check data) ((roots.drop 2).take 3) = true := by decide +kernel

set_option profiler true in
#count_heartbeats in
theorem three : allList (check data) ((roots.drop 2).drop 3) = true := by decide +kernel

theorem join (f : Graph → Bool) (n : ℕ) (l : List Graph)
    (a : allList f (l.take n) = true) (b : allList f (l.drop n) = true) :
    allList f l = true :=
  (allList_iff _ _).mpr fun g hg =>
    have eq : l.take n ++ l.drop n = l := List.take_append_drop _ _
    have mem : g ∈ l.take n ++ l.drop n := eq.symm ▸ hg
    (List.mem_append.mp mem).elim ((allList_iff _ _).mp a g) ((allList_iff _ _).mp b g)

theorem all_roots : allList (check data) roots = true :=
  join _ 2 roots one (join _ 3 (roots.drop 2) two three)

theorem complete : Done Whole.census Funded.Ordered.input :=
  include_paid Funded.Ordered.paid (verified checked all_roots)

/-- Consume any aligned prefix whose remaining keys are among these 34. -/
theorem traversal {a b tail : List Graph} (h : Forest.Reduction a b)
    (sub : b ⊆ Funded.Ordered.input)
    (gen : Generation.Priority.Reached 18 (a++tail))
    (walk : Refine.Walks Whole.census (Funded.Ordered.remaining tail)) :
    Cover.Traversal Whole.census :=
  Images.finish_prefix h (fun g hg => complete g (sub hg)) gen walk

#print axioms starts
#print axioms positive
#print axioms absent
#print axioms all_roots
#print axioms complete
#print axioms traversal
end Thomson18.Deletion.Images.Catalog

