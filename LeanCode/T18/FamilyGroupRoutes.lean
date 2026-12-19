import T18.FamilyPilotSet
import T18.FamilyGroupSound
import T18.FamilyRoutes

/-! Twelve further groups selected from four independent census blocks.
The original list and tag comparisons remain on the proof path. -/
noncomputable section
namespace Thomson18.Families.More
open Queue Whole Whole.Factor
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1200000

theorem groups {g : ℕ} (hg : g ∈ FamilyGroup.Pilot.keys) : Staged g :=
  FamilyGroup.all FamilyGroup.Pilot.valid hg

def Remaining : Prop :=
  ∀ b ∈ census, b ∉ blocks0 → ∀ i, i < b.n → tag b i = 10 →
    key b i ∉ Tiny.pilot → key b i ∉ FamilyCheck.keys →
    key b i ∉ FamilyGroup.Pilot.keys → Staged (key b i)

theorem reduce (h : Remaining) : Families.Remaining :=
  fun b hb h0 i hi ht hx hy =>
    if hm : key b i ∈ FamilyGroup.Pilot.keys then groups hm else h b hb h0 i hi ht hx hy hm

theorem five (h : Remaining) (hc : ∀ X, Competitive X → Cover.Constraints X) :
    FactorChecks census 5 :=
  Families.five (reduce h) hc

#print axioms groups
#print axioms five
end Thomson18.Families.More
