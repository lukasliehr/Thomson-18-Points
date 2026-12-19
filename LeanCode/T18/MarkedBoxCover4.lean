import T18.MarkedBoxCases

/-! Finite cover of the remaining endpoint checks. -/
namespace Thomson18.Marked.Box12.E4
open Thomson18.Marked.Box12.Small
noncomputable section
set_option maxRecDepth 30000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 2000000
set_option Elab.async false

def covered (i j k : Fin 9) : Bool :=
  if (k ≤ j ∧ j ≤ i ∧ Run.possible (panels i) (panels j) (panels k) = true ∧
      ¬ (i = 1 ∧ j = 1 ∧ k = 1) ∧ ¬ (i = 8 ∧ j = 4 ∧ k = 1))
  then decide ((i,j,k) ∈ pending)
  else true

theorem allCovered : ∀ i j k : Fin 9, covered i j k = true := by decide +kernel

theorem coverage : ∀ i j k : Fin 9, k ≤ j → j ≤ i →
    Run.possible (panels i) (panels j) (panels k) = true →
    ¬ (i = 1 ∧ j = 1 ∧ k = 1) → ¬ (i = 8 ∧ j = 4 ∧ k = 1) →
    (i,j,k) ∈ pending := by
  intro i j k hk hj hp ha hb
  have he := allCovered i j k
  have hgood : k ≤ j ∧ j ≤ i ∧ Run.possible (panels i) (panels j) (panels k) = true ∧
      ¬ (i = 1 ∧ j = 1 ∧ k = 1) ∧ ¬ (i = 8 ∧ j = 4 ∧ k = 1) := ⟨hk,hj,hp,ha,hb⟩
  rw [covered,if_pos hgood] at he
  exact of_decide_eq_true he

#print axioms coverage
end
end Thomson18.Marked.Box12.E4
