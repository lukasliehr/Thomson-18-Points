import T18.FamilyBlockProof
import T18.CohortProof

/-! Eleven additional robust families on ordinary census blocks. -/
noncomputable section
namespace Thomson18.Families.Cohorts
open Queue Whole Whole.Factor
open scoped Classical
set_option Elab.async false

def Remaining : Prop :=
  ∀ b ∈ census, b ∉ blocks0 → ∀ i, i < b.n → tag b i = 10 →
    key b i ∉ Tiny.pilot → key b i ∉ FamilyCheck.keys → key b i ∉ FamilyGroup.Pilot.keys →
    key b i ∉ FamilyGroup.KronBatch.Extension.keys → key b i ∉ FamilyGroup.KronBatch.Cohort.keys →
    Staged (key b i)

theorem reduce (h : Remaining) : Expanded.Remaining :=
  fun b hb h0 i hi ht hx hy hz hw =>
    if hm : key b i ∈ FamilyGroup.KronBatch.Cohort.keys then
      FamilyGroup.KronBatch.Cohort.covered hm else h b hb h0 i hi ht hx hy hz hw hm

theorem five (h : Remaining) (hc : ∀ X, Competitive X → Cover.Constraints X) :
    FactorChecks census 5 :=
  Expanded.five (reduce h) hc

#print axioms five
end Thomson18.Families.Cohorts
