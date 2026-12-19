import T18.DeleteSecondBook

/-! Recompute all preferred subtrees on the next 28 residual roots. -/
noncomputable section
namespace Thomson18.Deletion.Images.Second
open CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 22000000
set_option profiler.threshold 10

def tail7 := input.drop 7
def tail14 := tail7.drop 7
def tail21 := tail14.drop 7

set_option profiler true in
#count_heartbeats in
theorem first : allList (check data) (input.take 7) = true := by decide +kernel

set_option profiler true in
#count_heartbeats in
theorem second : allList (check data) (tail7.take 7) = true := by decide +kernel

set_option profiler true in
#count_heartbeats in
theorem third : allList (check data) (tail14.take 7) = true := by decide +kernel

set_option profiler true in
#count_heartbeats in
theorem fourth : allList (check data) tail21 = true := by decide +kernel

theorem all_roots : allList (check data) input = true :=
  Catalog.join _ 7 input first
    (Catalog.join _ 7 tail7 second (Catalog.join _ 7 tail14 third fourth))

theorem complete : Done Whole.census input := Extra.complete checked all_roots

def combined := Funded.Ordered.input ++ input

theorem all_done : Done Whole.census combined := Extra.combined Catalog.complete complete

#print axioms complete
#print axioms all_done
end Thomson18.Deletion.Images.Second
