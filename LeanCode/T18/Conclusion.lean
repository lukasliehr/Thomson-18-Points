import T18.Centers
import T18.Equality
import T18.GeometryBase
import T18.Gap
import T18.HeightDigits

/-! Combining Sections 8–11. The output is the exact Showcase proposition.
There are no postulated lemmas here. Every outstanding premise is an
ordinary theorem parameter. -/

noncomputable section
namespace Thomson18
open scoped RealInnerProductSpace

def Hull (X : Configuration) : Prop :=
  (supportSets X 2).ncard = 48 ∧
  (supportSets X 3).ncard = 32 ∧
  (∀ n : ℕ, 4 ≤ n → supportSets X n = ∅)

def RestrictedMin (p : ℝ × ℝ) : Prop :=
  ∀ q, Height.J q → p ≠ q → Height.f p < Height.f q

def EnergyDigits (p : ℝ × ℝ) : Prop :=
  StrictDigits (Height.f p)
    1200844674474923186430879863802260987762809341873729040434494099583336579326092259505532346126945306232 100

theorem minimizing_pair_unique {p q : ℝ × ℝ}
    (hm : RestrictedMin p) (hq : Height.J q) (he : Height.f q ≤ Height.f p) : q = p :=
  (Classical.byContradiction fun hne => (hm q hq (Ne.symm hne)).not_ge he)

set_option maxHeartbeats 1500000 in
theorem thomson_eighteen_of {p : ℝ × ℝ}
    (hl : Localization)
    (hp : Height.K p)
    (hm : RestrictedMin p)
    (he : EnergyDigits p)
    (hs : Gap.Stationary (rings p.1 p.2))
    (hc : Gap.Coercive (rings p.1 p.2))
    (hgroup : (Symmetries (rings p.1 p.2)).ncard = 16)
    (hhull : Hull (rings p.1 p.2)) :
    ∃! p : ℝ × ℝ,
      StrictDigits p.1 675147168450299624849663852419670019158890846107568140591326686466757355836231154481285087 90 ∧
      StrictDigits p.2 203410424343164995954981158919754598129978946013988007288443337501338158472157597407654700 90 ∧
      let x := rings p.1 p.2
      Admissible x ∧
      (∀ y : Configuration, Admissible y →
        energy x ≤ energy y ∧ (energy y = energy x ↔ Congruent x y)) ∧
      StrictDigits (energy x)
        1200844674474923186430879863802260987762809341873729040434494099583336579326092259505532346126945306232 100 ∧
      (Symmetries x).ncard = 16 ∧
      (supportSets x 2).ncard = 48 ∧
      (supportSets x 3).ncard = 32 ∧
      (∀ n : ℕ, 4 ≤ n → supportSets x n = ∅) :=
  let hd := Height.digits_of_K hp
  let ha := rings_admissible hd.1 hd.2
  let hJ := Height.J_of_digits (p := p) hd.1 hd.2
  let hf := Gap.frame_rings hJ.1 hJ.2
  have hg : LocalGap (rings p.1 p.2) :=
    fun _ hy hn => Gap.local_gap ha hy hf hs hc hn
  have hop : Optimal (rings p.1 p.2) :=
    optimal_of_gap ha (digits_le_upper he) (Centers.ring_centers hd.1 hd.2) hl hg
  ⟨p, ⟨hd.1, hd.2, ha, hop, he, hgroup, hhull⟩,
    fun q hq =>
      minimizing_pair_unique hm (Height.J_of_digits (p := q) hq.1 hq.2.1)
        (hq.2.2.2.1 _ ha).1⟩

#print axioms thomson_eighteen_of
end Thomson18
