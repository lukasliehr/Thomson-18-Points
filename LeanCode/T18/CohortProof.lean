import T18.CohortBatch
import T18.FamilyBatchKronSound

noncomputable section
namespace Thomson18.Whole.Factor.FamilyGroup.KronBatch.Cohort
set_option Elab.async false

theorem covered {g : ℕ} (hg : g ∈ keys) : Staged g :=
  KronBatch.all checked hg

#print axioms covered
end Thomson18.Whole.Factor.FamilyGroup.KronBatch.Cohort
