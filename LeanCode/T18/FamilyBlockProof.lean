import T18.FamilyBatchKronSound
import T18.FamilyGroupRoutes
import T18.ExtraFamilies.P00
import T18.ExtraFamilies.P01
import T18.ExtraFamilies.P02
import T18.ExtraFamilies.P03
import T18.ExtraFamilies.P04

noncomputable section
namespace Thomson18.Whole.Factor.FamilyGroup.KronBatch.Extension
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000
set_option Elab.async false
def records := (P00.rs ++ (P01.rs ++ (P02.rs ++ (P03.rs ++ P04.rs))))
theorem checked : Valid records := (KronBatch.append P00.done_all (KronBatch.append P01.done_all (KronBatch.append P02.done_all (KronBatch.append P03.done_all P04.done_all))))

def keys := records.flatMap Record.keys
theorem count : keys.length = 1794 := by decide +kernel
theorem covered {g : ℕ} (hg : g ∈ keys) : Staged g := KronBatch.all checked hg
#print axioms covered
end Thomson18.Whole.Factor.FamilyGroup.KronBatch.Extension

namespace Thomson18.Families.Expanded
open Queue Whole Whole.Factor
open scoped Classical
set_option Elab.async false
def Remaining : Prop :=
  ∀ b ∈ census, b ∉ blocks0 → ∀ i, i < b.n → tag b i = 10 →
    key b i ∉ Tiny.pilot → key b i ∉ FamilyCheck.keys →
    key b i ∉ FamilyGroup.Pilot.keys → key b i ∉ FamilyGroup.KronBatch.Extension.keys →
    Staged (key b i)

theorem reduce (h : Remaining) : More.Remaining :=
  fun b hb h0 i hi ht hx hy hz =>
    if hm : key b i ∈ FamilyGroup.KronBatch.Extension.keys then
      FamilyGroup.KronBatch.Extension.covered hm else h b hb h0 i hi ht hx hy hz hm

theorem five (h : Remaining) (hc : ∀ X, Competitive X → Cover.Constraints X) :
    FactorChecks census 5 :=
  More.five (reduce h) hc
#print axioms five
end Thomson18.Families.Expanded
