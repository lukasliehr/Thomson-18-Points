import T18.WholeRoutes
import T18.FactorRegistry
import T18.FactorSound

/-! All degree-six cases of C08 are dispatched by the original census
indices. The graph-domain condition is supplied once by the global analysis. -/
noncomputable section
namespace Thomson18.FactorReplay
open Whole Queue

theorem checked_real {g w : ℕ} (h : run g w = true) {X : Configuration}
    (hx : Admissible X) (hd : Geometric X) (hg : Realizes X g) : U < energy X := by
  simp only [run,force] at h
  exact sound h hx hd hg

/-- No arithmetic premise remains for the degree-six whole records. -/
theorem six (dom : DomainConditions) : FactorChecks census 6 :=
  fun b hb i hi ht X hx hg =>
    let ⟨_,hw⟩ := Registry.complete b hb i hi ht
    hx.2.2.not_gt (checked_real hw hx.1 (dom X hx) hg)

#print axioms Registry.complete
#print axioms six
end Thomson18.FactorReplay
