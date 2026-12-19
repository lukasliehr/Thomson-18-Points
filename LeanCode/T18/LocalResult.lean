import T18.Candidate
import T18.Matrix

/-! The complete local result and the global statement under the
localization condition of Section 8. -/

noncomputable section
namespace Thomson18

theorem Candidate.coercive {p : ℝ × ℝ} (hc : Candidate p) : Gap.Coercive (rings p.1 p.2) :=
  LocalMatrix.coercive hc.digitsA hc.digitsB hc.adm

theorem Candidate.local_gap {p : ℝ × ℝ} (hc : Candidate p) : LocalGap (rings p.1 p.2) :=
  let hj := Height.J_of_digits (p := p) hc.digitsA hc.digitsB
  let hf := Gap.frame_rings hj.1 hj.2
  fun _ hy hn => Gap.local_gap hc.adm hy hf hc.critical hc.coercive hn

theorem local_thomson_eighteen : ∃! p, Candidate p ∧ LocalGap (rings p.1 p.2) :=
  let ⟨p, hp, h⟩ := existsUnique_candidate
  ⟨p, ⟨hp, hp.local_gap⟩, fun q hq => h q hq.1⟩

theorem thomson_eighteen_of_localization (hl : Localization) :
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
  let ⟨_, hp⟩ := existsUnique_candidate.exists
  thomson_eighteen_of hl hp.small hp.minimal hp.energyDigits hp.critical
    hp.coercive hp.symmetries hp.faces

#print axioms local_thomson_eighteen
#print axioms thomson_eighteen_of_localization
end Thomson18
