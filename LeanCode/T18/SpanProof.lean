import T18.SpanChecks
import T18.TritExtension
import T18.OrderedTinyCells
import T18.FactorTinyProof
import T18.WholeRoutes

/-! The held-out tranche reuses the 1,790 existing price certificates.
All 19 additions have a valid lower bound by a quadratic difference. -/
noncomputable section
namespace Thomson18.Tiny.Hold
open CAP CAP.Enum Whole Queue
set_option Elab.async false
set_option maxRecDepth 55000
set_option maxHeartbeats 26000000

theorem extended : Extension.valid Ordinary.bank bank links = true := by decide +kernel

theorem verified : Certified bank :=
  Extension.certified Ordinary.certified extended

def ofWord (b : Ordinary.Batch) (x : ℕ) := key b.b (Ordinary.ordinal x)

def keys : List ℕ := batches.flatMap fun b => b.rs.map (ofWord b)

theorem receipt {b : Ordinary.Batch} (hb : b ∈ batches) {x : ℕ} (hx : x ∈ b.rs) :
    run bank (ofWord b x) (Ordinary.fst x) (Ordinary.snd x) = true :=
  (Bool.and_eq_true_iff.mp
    ((allList_iff (Ordinary.testUsing (run bank) b.b) b.rs).mp (tested b hb) x hx)).2

theorem done (hc : ∀ X, Competitive X → Cover.Constraints X) :
    ∀ g ∈ keys, DomainConditions → Rejects g := by
  intro g hg _ X hx hr
  obtain ⟨b,hb,hg'⟩ := List.mem_flatMap.mp hg
  obtain ⟨x,hm,rfl⟩ := List.mem_map.mp hg'
  exact Tiny.sound nonempty verified (receipt hb hm) hx (hc X hx) hr

theorem count : keys.length = 182 := by decide +kernel
theorem distinct : keys.Nodup := by decide +kernel
#print axioms extended
#print axioms verified
#print axioms done
#print axioms distinct
end Thomson18.Tiny.Hold
