import T18.SweepProof
import T18.Sweep.S4B16
import T18.Sweep.S4B17
import T18.Sweep.S4B18
import T18.Sweep.S4B19
import T18.Sweep.S4B20
import T18.Sweep.S4B21
import T18.Sweep.S4B22
import T18.Sweep.S4B23
import T18.Sweep.S4B24
import T18.Sweep.S4B25
import T18.Sweep.S4B26
import T18.Sweep.S4B27
import T18.Sweep.S4B28
import T18.Sweep.S4B29
import T18.Sweep.S4B30
import T18.Sweep.S4B31
import T18.Sweep.S4B32
import T18.Sweep.S4B33
import T18.Sweep.S4B34
import T18.Sweep.S4B35
import T18.Sweep.S5B09
import T18.Sweep.S5B10
import T18.Sweep.S5B11
import T18.Sweep.S5B12
import T18.Sweep.S5B13
import T18.Sweep.S5B14
import T18.Sweep.S5B15
import T18.Sweep.S5B16
import T18.Sweep.S5B17
import T18.Sweep.S5B18
import T18.Sweep.S5B19
import T18.Sweep.S5B20

noncomputable section
namespace Thomson18.Whole.Factor.FamilyGroup.KronBatch.Bulk
set_option Elab.async false
set_option maxRecDepth 44000
set_option maxHeartbeats 65000000
def records := (((((S4B16.rs ++ S4B17.rs) ++ (S4B18.rs ++ S4B19.rs)) ++ ((S4B20.rs ++ S4B21.rs) ++ (S4B22.rs ++ S4B23.rs))) ++ (((S4B24.rs ++ S4B25.rs) ++ (S4B26.rs ++ S4B27.rs)) ++ ((S4B28.rs ++ S4B29.rs) ++ (S4B30.rs ++ S4B31.rs)))) ++ ((((S4B32.rs ++ S4B33.rs) ++ (S4B34.rs ++ S4B35.rs)) ++ ((S5B09.rs ++ S5B10.rs) ++ (S5B11.rs ++ S5B12.rs))) ++ (((S5B13.rs ++ S5B14.rs) ++ (S5B15.rs ++ S5B16.rs)) ++ ((S5B17.rs ++ S5B18.rs) ++ (S5B19.rs ++ S5B20.rs)))))
theorem valid : Valid records := (KronBatch.append (KronBatch.append (KronBatch.append (KronBatch.append (KronBatch.append S4B16.paid S4B17.paid) (KronBatch.append S4B18.paid S4B19.paid)) (KronBatch.append (KronBatch.append S4B20.paid S4B21.paid) (KronBatch.append S4B22.paid S4B23.paid))) (KronBatch.append (KronBatch.append (KronBatch.append S4B24.paid S4B25.paid) (KronBatch.append S4B26.paid S4B27.paid)) (KronBatch.append (KronBatch.append S4B28.paid S4B29.paid) (KronBatch.append S4B30.paid S4B31.paid)))) (KronBatch.append (KronBatch.append (KronBatch.append (KronBatch.append S4B32.paid S4B33.paid) (KronBatch.append S4B34.paid S4B35.paid)) (KronBatch.append (KronBatch.append S5B09.paid S5B10.paid) (KronBatch.append S5B11.paid S5B12.paid))) (KronBatch.append (KronBatch.append (KronBatch.append S5B13.paid S5B14.paid) (KronBatch.append S5B15.paid S5B16.paid)) (KronBatch.append (KronBatch.append S5B17.paid S5B18.paid) (KronBatch.append S5B19.paid S5B20.paid)))))
def keys := records.flatMap Record.keys
theorem count : keys.length = 40428 := by decide +kernel

theorem covered {g : ℕ} (hg : g ∈ keys) : Staged g := KronBatch.all valid hg
#print axioms valid
#print axioms count
#print axioms covered
end Thomson18.Whole.Factor.FamilyGroup.KronBatch.Bulk

namespace Thomson18.Families.Bulk
open Queue Whole Whole.Factor
open scoped Classical
set_option Elab.async false

def Remaining : Prop :=
  ∀ b ∈ census, b ∉ blocks0 → ∀ i, i < b.n → tag b i = 10 →
    key b i ∉ Tiny.pilot → key b i ∉ FamilyCheck.keys → key b i ∉ FamilyGroup.Pilot.keys →
    key b i ∉ FamilyGroup.KronBatch.Extension.keys → key b i ∉ FamilyGroup.KronBatch.Cohort.keys →
    key b i ∉ FamilyGroup.KronBatch.Sweep.keys → key b i ∉ FamilyGroup.KronBatch.Bulk.keys →
    Staged (key b i)

theorem reduce (h : Remaining) : Swept.Remaining :=
  fun b hb h0 i hi ht hx hy hz hw hp hq =>
    if hm : key b i ∈ FamilyGroup.KronBatch.Bulk.keys then
      FamilyGroup.KronBatch.Bulk.covered hm else h b hb h0 i hi ht hx hy hz hw hp hq hm

theorem five (h : Remaining) (hc : ∀ X, Competitive X → Cover.Constraints X) :
    FactorChecks census 5 :=
  Swept.five (reduce h) hc
#print axioms five
end Thomson18.Families.Bulk
