import T18.DeleteForestBlocks

/-! Continue on the exact ordered remainder of the two earlier frames.
The only new proposal is a 57-bit flag word. -/

noncomputable section
open CAP.Enum
namespace Thomson18.Deletion.Forest.Trial

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 14000
set_option profiler.threshold 5

def flags := 0x91ddefaefffbbb
def roots := selected flags Strip.Pilot.rest

set_option profiler true in
#count_heartbeats in
theorem accepted : allList verify roots = true := by decide +kernel

theorem closed : Sealed roots := list_ok accepted
theorem fallback : verify 31962982022794075166271202233891772580333922824 = false := by decide +kernel

def prior := Trail.Paired.roots ++ Refine.Pilot.sample ++ Strip.Pilot.doneKeys
theorem count : roots.length = 42 ∧ (without roots Strip.Pilot.rest).length = 15 ∧
    (prior ++ roots).length = 149 ∧ (prior ++ roots).Nodup := by decide +kernel

def remaining (seeds : List Graph) := Strip.Pilot.remaining (without roots seeds)

theorem traversal {seeds : List Graph} {xs : List Whole.Block}
    (generation : Generation.Priority.Reached 18 seeds)
    (walk : Refine.Walks xs (remaining seeds)) : Cover.Traversal xs :=
  (closed.skip seeds).traversal generation walk

#print axioms accepted
#print axioms closed
#print axioms fallback
#print axioms count
#print axioms traversal
end Thomson18.Deletion.Forest.Trial
