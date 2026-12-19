import T18.GlobalWholeData
import T18.GlobalBatch
import T18.WholeRoutes
import T18.WholeArchive

/-! From finite integer payload checks to the two whole-graph exclusions.
The 82 degree-five entries already proved do not reappear as hypotheses. -/
noncomputable section
namespace Thomson18.Whole
open Queue Zonal
open scoped Classical

namespace Factor

def coeff (d g : ℕ) (i j : Label) (s : Fin 16) :=
  prices d (knot d g i j s.val) (knot d g i j (s.val+1))

def base (d g : ℕ) (i j : Label) (s : Fin 16) :=
  constant d (knot d g i j s.val) (knot d g i j (s.val+1))

theorem pair_table {d g : ℕ} (hd : d = 5 ∨ d = 6) {X : Configuration}
    (hx : Admissible X) (dom : Geometric X) (hg : Realizes X g)
    (i j : Label) (hij : i < j) :
    ∃ s : Fin 16, Nonempty (Table degree ‖X i-X j‖ (coeff d g i j s) (base d g i j s)) :=
  let ⟨s,_,_,h1,h2,hs,hr⟩ := active_segment hx dom hg d i j hij
  ⟨s, make_table hd (knot_pos d g i j s.isLt.le) (knot_pos d g i j s.isLt) h1 h2 hs hr⟩

/-- The finite comparison excludes every realization of the graph in the
geometric domain. In particular, it does not require stationarity. -/
theorem sound {d g : ℕ} (hd : d = 5 ∨ d = 6) (hc : Certificate d g)
    {X : Configuration} (hx : Admissible X) (dom : Geometric X) (hg : Realizes X g) :
    U < energy X :=
  let ⟨w,_,ha⟩ := hc
  let F := decode d w
  let seg := fun i j => if h : i < j then Classical.choose (pair_table hd hx dom hg i j h) else 0
  have tab (i j : Label) (h : i < j) :
      Nonempty (Table degree ‖X i-X j‖ (coeff d g i j (seg i j)) (base d g i j (seg i j))) := by
    simpa only [seg, dif_pos h] using Classical.choose_spec (pair_table hd hx dom hg i j h)
  V05 degree F (minimum g F)
    (fun i j => coeff d g i j (seg i j)) (fun i j => base d g i j (seg i j))
    hx (fun i j h => Classical.choice (tab i j h))
    (fun i j _ k => minimum_le g F i j (seg i j, k)) ha

end Factor

/-- All outstanding records of one factor degree. Each indexed predicate
is an integer test on a bounded witness, with no competitor quantifier. -/
def IntegerFactors (d : ℕ) : Prop :=
  ∀ b ∈ census, (d = 5 → b ∉ blocks0) →
    ∀ i, i < b.n → tag b i = d + 5 → Factor.Certificate d (key b i)

theorem factor_checks {d : ℕ} (hd : d = 5 ∨ d = 6) (h : IntegerFactors d)
    (dom : DomainConditions) : FactorChecks census d :=
  fun b hb i hi ht =>
    if hx : d = 5 ∧ b ∈ blocks0 then
      Zonal.Lanes.Batch.block0_routes dom b hx.2 i hi (hx.1 ▸ ht)
    else
      let hc := h b hb (fun e h0 => hx ⟨e,h0⟩) i hi ht
      fun X hX hg => hX.2.2.not_gt (Factor.sound hd hc hX.1 (dom X hX) hg)

#print axioms Factor.sound
#print axioms factor_checks
end Thomson18.Whole

