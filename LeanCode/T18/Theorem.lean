import T18.Combined

/-!
# The theorem in the form of the proof

`Thomson18.thomson_eighteen` is the theorem for 18 points in the terms of the proof: with the
definitions of `T18/Basic.lean`, for the family `Thomson18.rings`, with the two heights and the
energy enclosed between consecutive integers after multiplication by a power of ten
(`Thomson18.StrictDigits`), and with the numbers of the symmetries and of the sets of labels in a
supporting plane. It states in addition that the pair of the two heights is unique.

`Thomson18.thomson_eighteen_of_checks` derives the theorem from the finite inputs of the proof,
which are the fields of the structure `Thomson18.Pending` of `T18/FullReduction.lean`. That
structure has no field left: every finite input is a theorem, proved by the Lean kernel from the
certificates. The file `Showcase_WithProofs.lean` passes from this theorem to the statement of
`Showcase.lean`.
-/

noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace Thomson18

/-- Global Coulomb minimization for 18 distinct points on the unit sphere. -/
theorem thomson_eighteen :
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
  thomson_eighteen_of_checks ⟨⟩

end Thomson18

/--
info: 'Thomson18.thomson_eighteen' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Thomson18.thomson_eighteen
