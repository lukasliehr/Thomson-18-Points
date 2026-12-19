import T18.LocalResult
import T18.FullReduction

/-! Specialize the conditional local-to-global theorem to the checked
archives. The outstanding inputs are the fields of Thomson18.Pending. -/

namespace Thomson18

theorem thomson_eighteen_of_checks (h : Pending) :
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
  thomson_eighteen_of_localization h.localization

#print axioms thomson_eighteen_of_checks
end Thomson18
