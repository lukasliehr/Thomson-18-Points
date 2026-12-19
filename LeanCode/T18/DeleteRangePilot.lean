import T18.DeleteRange
import T18.DeleteStripPilot

/-!
The first 64-key frame is placed in a balanced lookup tree. Only the
tag stream is read by the two window certificates. The dictionary
and the earlier frame must yield exactly the same residual list.
-/

noncomputable section
open Thomson18.Generation.Packed (Bank plain)
namespace Thomson18.Deletion.Strip.Pilot.BankTest

set_option Elab.async false
set_option maxHeartbeats 9000000
set_option maxRecDepth 16000
set_option profiler.threshold 5

def build (key : ℕ → Graph) : ℕ → ℕ → Bank
  | 0,i => .leaf (key i)
  | n+1,i => .branch (2^n) (build key n i) (build key n (i+2^n))

def bank := build left.key 6 0
def lowerTags := left.tags % 2^160
def upperTags := left.tags >>> 160

theorem good : bank.good = true := by decide +kernel
theorem length : bank.count = 64 := by decide +kernel
theorem same : bank.list.map plain = left.roots := by decide +kernel
theorem past_end : Window.check bank 64 1 31 = false := by decide +kernel

set_option profiler true in
#count_heartbeats in
theorem lower_ok : Window.check bank 0 32 lowerTags = true := by decide +kernel

set_option profiler true in
#count_heartbeats in
theorem upper_ok : Window.check bank 32 32 upperTags = true := by decide +kernel

def todo := Window.residual bank 0 32 lowerTags ++ Window.residual bank 32 32 upperTags

theorem same_residual : todo = left.residual := by decide +kernel

theorem joined : Window bank 0 64 todo :=
  (Window.checked lower_ok).append (Window.checked upper_ok)

theorem covered : Reduction left.roots left.residual :=
  have valid := joined.finish good length
  by simpa only [same,same_residual] using valid

theorem traversal {xs : List Whole.Block}
    (h : Generation.Priority.Reached 18 (bank.list.map plain))
    (rest : Refine.Walks xs (Refine.Pilot.remaining todo)) : Cover.Traversal xs :=
  (joined.finish good length).traversal h rest

#print axioms same_residual
#print axioms joined
#print axioms covered
#print axioms traversal
end Thomson18.Deletion.Strip.Pilot.BankTest

