import T18.FamilyBatchKronKernel
import T18.FamilyArithmeticKronScore
import T18.FamilyGroupSound

noncomputable section
namespace Thomson18.Whole.Factor.FamilyGroup.KronBatch
open Queue
set_option maxHeartbeats 1200000
set_option Elab.async false

theorem covered {r : Record} (h : Verified r) {g : ℕ} (hg : g ∈ r.keys) : Staged g := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hg
  have hx := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (h.eligible i hi)).2).2
  have a := FamilyArithmetic.Kron.sound h.arithmetic
  exact shared_staged a.1 a.2 (admits h.columns_ok hx)

theorem all {xs : List Record} (h : Valid xs) {g : ℕ} (hg : g ∈ xs.flatMap Record.keys) : Staged g :=
  let ⟨r,hr,hm⟩ := List.mem_flatMap.mp hg
  covered (h r hr) hm

#print axioms all
end Thomson18.Whole.Factor.FamilyGroup.KronBatch
