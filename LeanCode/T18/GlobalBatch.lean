import T18.GlobalBatchData
import T18.GlobalBatchSound
import T18.QueueReduction
import T18.GlobalResidual

/-!
The 82 degree-five records of the first whole-graph block. Applies the
factor criterion to the actual key and tag of every record with tag 10.
-/
noncomputable section
namespace Thomson18.Zonal.Lanes.Batch
open CAP.Enum Queue Whole

theorem block0_five {b : Block} (hb : b ∈ blocks0) {i : ℕ} (hi : i < b.n)
    (ht : tag b i = 10) {X : Configuration} (hx : Admissible X)
    (hd : Geometric X) (hg : Realizes X (key b i)) : U < energy X :=
  let ⟨r, hr, he⟩ := five_mem ((allList_iff _ _).mp covers b hb) i hi ht
  Rec.exclude (valid r hr) (he.symm ▸ hg) hx hd

/-- The target of `Whole.FactorChecks blocks0 5`, with the geometric
domain condition supplied by the global analysis. -/
theorem block0_routes (hd : DomainConditions) :
    ∀ b ∈ blocks0, ∀ i, i < b.n → tag b i = 5 + 5 →
    ∀ X, Competitive X → Realizes X (key b i) → False :=
  fun _ hb _ hi ht _ hx hg => hx.2.2.not_gt (block0_five hb hi ht hx.1 (hd _ hx) hg)

#print axioms block0_five
#print axioms block0_routes

#print axioms Zonal.C01_coefficients
#print axioms Zonal.CAP_projection
#print axioms Zonal.V05

