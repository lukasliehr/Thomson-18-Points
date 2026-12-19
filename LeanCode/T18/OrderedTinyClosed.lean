import T18.OrderedTinyChecks
import T18.OrderedTinyCells
import T18.FactorTinyProof
import T18.WholeRoutes

/-! Shared trit Gram corrections for ordinary deficits three through five.
Every key is read directly at its original tag-ten census position. -/
noncomputable section
namespace Thomson18.Tiny.Ordinary
open CAP.Enum Whole Queue
set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 4000000

def graphOf (a : Batch) (r : ℕ) := key a.b (ordinal r)

def keys : List ℕ := batches.flatMap fun a => a.rs.map (graphOf a)

theorem paid {a : Batch} (h : a ∈ batches) {r : ℕ} (hr : r ∈ a.rs) :
    ordinal r < a.b.n ∧ tag a.b (ordinal r) = 10 ∧
    run bank (graphOf a r) (fst r) (snd r) = true := by
  have he := (allList_iff (testUsing (run bank) a.b) a.rs).mp (acceptedAll a h) r hr
  have hp := Bool.and_eq_true_iff.mp he
  have hu := Bool.and_eq_true_iff.mp hp.1
  exact ⟨Nat.blt_eq.mp hu.1, Nat.beq_eq.mp hu.2, hp.2⟩

theorem excludes {g : ℕ} (hg : g ∈ keys) {X : Configuration} (hx : Competitive X)
    (hc : Cover.Constraints X) (hr : Realizes X g) : False := by
  obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp hg
  obtain ⟨r,h,rfl⟩ := List.mem_map.mp hm
  exact Tiny.sound positive certified (paid ha h).2.2 hx hc hr

theorem done (hc : ∀ X, Competitive X → Cover.Constraints X) :
    ∀ g ∈ keys, DomainConditions → Rejects g :=
  fun _ h _ X hx hr => excludes h hx (hc X hx) hr

theorem count : keys.length = 177 := by decide +kernel
set_option maxHeartbeats 20000000 in
theorem distinct : keys.Nodup := by decide +kernel

#print axioms done
#print axioms count
#print axioms distinct
end Thomson18.Tiny.Ordinary

