import T18.CohortRoutes
import T18.Sweep.S4B08
import T18.Sweep.S4B09
import T18.Sweep.S4B10
import T18.Sweep.S4B11
import T18.Sweep.S4B12
import T18.Sweep.S4B13
import T18.Sweep.S4B14
import T18.Sweep.S4B15
import T18.Sweep.S5B05
import T18.Sweep.S5B06
import T18.Sweep.S5B07
import T18.Sweep.S5B08

noncomputable section
namespace Thomson18.Whole.Factor.FamilyGroup.KronBatch.Sweep
set_option maxRecDepth 44000
set_option maxHeartbeats 32000000
set_option Elab.async false
def records := ((((S4B08.rs ++ S4B09.rs) ++ (S4B10.rs ++ S4B11.rs)) ++ ((S4B12.rs ++ S4B13.rs) ++ (S4B14.rs ++ S4B15.rs))) ++ ((S5B05.rs ++ S5B06.rs) ++ (S5B07.rs ++ S5B08.rs)))
theorem valid : Valid records := (KronBatch.append (KronBatch.append (KronBatch.append (KronBatch.append S4B08.paid S4B09.paid) (KronBatch.append S4B10.paid S4B11.paid)) (KronBatch.append (KronBatch.append S4B12.paid S4B13.paid) (KronBatch.append S4B14.paid S4B15.paid))) (KronBatch.append (KronBatch.append S5B05.paid S5B06.paid) (KronBatch.append S5B07.paid S5B08.paid)))
def keys := records.flatMap Record.keys
theorem count : keys.length = 11109 := by decide +kernel

theorem covered {g : ℕ} (hg : g ∈ keys) : Staged g := KronBatch.all valid hg
#print axioms valid
#print axioms count
#print axioms covered
end Thomson18.Whole.Factor.FamilyGroup.KronBatch.Sweep

namespace Thomson18.Families.Swept
open Queue Whole Whole.Factor
open scoped Classical
set_option Elab.async false

def Remaining : Prop :=
  ∀ b ∈ census, b ∉ blocks0 → ∀ i, i < b.n → tag b i = 10 →
    key b i ∉ Tiny.pilot → key b i ∉ FamilyCheck.keys → key b i ∉ FamilyGroup.Pilot.keys →
    key b i ∉ FamilyGroup.KronBatch.Extension.keys → key b i ∉ FamilyGroup.KronBatch.Cohort.keys →
    key b i ∉ FamilyGroup.KronBatch.Sweep.keys → Staged (key b i)

theorem reduce (h : Remaining) : Cohorts.Remaining :=
  fun b hb h0 i hi ht hx hy hz hw hp =>
    if hm : key b i ∈ FamilyGroup.KronBatch.Sweep.keys then
      FamilyGroup.KronBatch.Sweep.covered hm else h b hb h0 i hi ht hx hy hz hw hp hm

theorem five (h : Remaining) (hc : ∀ X, Competitive X → Cover.Constraints X) :
    FactorChecks census 5 :=
  Cohorts.five (reduce h) hc
#print axioms five
end Thomson18.Families.Swept
