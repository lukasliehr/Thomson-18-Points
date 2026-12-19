import T18.Conclusion
import T18.Geometry
import T18.Height
import T18.GapCritical

/-! The witness construction is independent of the global graph search. -/

noncomputable section
namespace Thomson18

structure Candidate (p : ℝ × ℝ) : Prop where
  small : Height.K p
  minimal : RestrictedMin p
  digitsA : StrictDigits p.1 675147168450299624849663852419670019158890846107568140591326686466757355836231154481285087 90
  digitsB : StrictDigits p.2 203410424343164995954981158919754598129978946013988007288443337501338158472157597407654700 90
  adm : Admissible (rings p.1 p.2)
  critical : Gap.Stationary (rings p.1 p.2)
  energyDigits : EnergyDigits p
  symmetries : (Symmetries (rings p.1 p.2)).ncard = 16
  faces : Hull (rings p.1 p.2)

theorem candidate_of_restricted {p : ℝ × ℝ} (hp : Height.K p) (hm : RestrictedMin p) :
    Candidate p :=
  let d := Height.digits_of_K hp
  let ha := rings_admissible d.1 d.2
  ⟨hp, hm, d.1, d.2, ha, Gap.stationary_rings hp ha hm, Height.energy_digits_of_K hp,
    rings_symmetries d.1 d.2, rings_support d.1 d.2⟩

theorem existsUnique_candidate : ∃! p, Candidate p :=
  let ⟨p, hp, hm⟩ := Height.exists_restricted
  let h := candidate_of_restricted hp hm
  have hj := Height.J_of_digits (p := p) h.digitsA h.digitsB
  ⟨p, h, fun q hq => Classical.byContradiction fun hn =>
    (hq.minimal p hj hn).not_ge (hm q
      (Height.J_of_digits (p := q) hq.digitsA hq.digitsB) (Ne.symm hn)).le⟩

theorem exists_competitive_minimizer :
    ∃ X, minimizes X ∧ Gap.Stationary X ∧ energy X ≤ U :=
  let ⟨p, hp⟩ := existsUnique_candidate.exists
  let ⟨X, hx⟩ := exists_minimizer _ hp.adm
  ⟨X, hx, stationary_of_minimizes hx, (hx.2 _ hp.adm).trans (digits_le_upper hp.energyDigits)⟩

#print axioms existsUnique_candidate
#print axioms exists_competitive_minimizer
end Thomson18
