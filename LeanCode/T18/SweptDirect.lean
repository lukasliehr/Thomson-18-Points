import T18.SweepProof
import T18.D5Small

/-! Two small census blocks are covered in full. Every graph in the
other blocks retains the earlier conditional price and tag checks. -/
noncomputable section
namespace Thomson18.Families.DirectBlocks
open Whole Whole.Factor Queue
open scoped Classical
set_option Elab.async false

def Remaining : Prop :=
  ∀ b ∈ census, b ∉ blocks0 → b ∉ Direct.Small.blocks → ∀ i, i < b.n → tag b i = 10 →
    key b i ∉ Tiny.pilot → key b i ∉ FamilyCheck.keys → key b i ∉ FamilyGroup.Pilot.keys →
    key b i ∉ FamilyGroup.KronBatch.Extension.keys → key b i ∉ FamilyGroup.KronBatch.Cohort.keys →
    key b i ∉ FamilyGroup.KronBatch.Sweep.keys → Staged (key b i)

theorem adapt (h : Remaining) : Swept.Remaining :=
  fun b hb h0 i hi ht hx hy hz hw hp hq =>
    if hd : b ∈ Direct.Small.blocks then Direct.Small.checked b hd i hi ht
    else h b hb h0 hd i hi ht hx hy hz hw hp hq

theorem five (h : Remaining) (hc : ∀ X, Competitive X → Cover.Constraints X) :
    FactorChecks census 5 :=
  Swept.five (adapt h) hc

#print axioms adapt
#print axioms five
end Thomson18.Families.DirectBlocks
