import T18.FactorTinyPilot
import T18.FactorSparseExample
import T18.GlobalStaged

/-! Remove the checked graph keys from the staged degree-five obligation.
The graph conditions also provide the original histogram trial. -/
noncomputable section
namespace Thomson18.Tiny
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
open Queue Whole
open scoped Classical

def pilot : List ℕ :=
  [Correction.Pilot.q.graph, Sample.g0, Sample.g1, Sample.g2,
    Sample.g3, Sample.g4, Sample.g5, Sample.g6, Sample.g7]

theorem distinct : pilot.Nodup := by decide +kernel

theorem exclude {g : ℕ} (hp : g ∈ pilot) {X : Configuration}
    (hx : Competitive X) (hc : Cover.Constraints X) (hg : Realizes X g) : False :=
  (List.mem_cons.mp hp).elim
    (fun e => Correction.Pilot.exclude hx hc
      ((Correction.Pilot.target.2.2.trans e.symm).symm ▸ hg))
    (fun h => Sample.excludes g h hx hc hg)

/-- The 82 earlier records and nine additional keys need no new atomic checks. -/
def Remaining : Prop :=
  ∀ b ∈ census, b ∉ blocks0 → ∀ i, i < b.n → tag b i = 10 →
    key b i ∉ pilot → Whole.Factor.Staged (key b i)

theorem five (h : Remaining) (hc : ∀ X, Competitive X → Cover.Constraints X) :
    FactorChecks census 5 :=
  have hd : DomainConditions := fun X hx =>
    let p := hc X hx
    p.separated.geometric hx.1 p.mixed hx.2.2
  fun b hb i hi ht =>
    if h₀ : b ∈ blocks0 then Zonal.Lanes.Batch.block0_routes hd b h₀ i hi ht
    else fun X hx hg =>
      if hp : key b i ∈ pilot then exclude hp hx (hc X hx) hg
      else hx.2.2.not_gt ((h b hb h₀ i hi ht hp).sound hx.1 (hd X hx) hg)

theorem remaining_of_staged (h : Factor.StagedChecks) : Remaining :=
  fun b hb h₀ i hi ht _ => h b hb h₀ i hi ht

#print axioms five
end Thomson18.Tiny

