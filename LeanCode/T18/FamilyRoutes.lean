import T18.FamilyLink
import T18.FamilyArithmetic
import T18.FactorTinyRoutes

/-! Reuse the same matrix and lower bounds for the 87 audited members.
The nine corrections and the initial 82 records remain available. -/
noncomputable section
namespace Thomson18.Families
open Whole Queue
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
set_option Elab.async false

theorem group : ∀ g ∈ Factor.FamilyCheck.keys, Factor.Staged g :=
  Factor.FamilyCheck.family Factor.FamilyArithmetic.fits Factor.FamilyArithmetic.verified

theorem different : Factor.FamilyCheck.keys.all (fun k => !(Tiny.pilot.contains k)) = true :=
  by decide +kernel

def Remaining : Prop :=
  ∀ b ∈ census, b ∉ blocks0 → ∀ i, i < b.n → tag b i = 10 →
    key b i ∉ Tiny.pilot → key b i ∉ Factor.FamilyCheck.keys → Factor.Staged (key b i)

theorem reduce (h : Remaining) : Tiny.Remaining :=
  fun b hb h0 i hi ht hx =>
    if hm : key b i ∈ Factor.FamilyCheck.keys then group _ hm else h b hb h0 i hi ht hx hm

theorem five (h : Remaining) (hc : ∀ X, Competitive X → Cover.Constraints X) :
    FactorChecks census 5 :=
  Tiny.five (reduce h) hc

#print axioms group
#print axioms five
end Thomson18.Families
