import T18.Penalty

/-! The equality step of Section 11, using localization, compactness,
the first variation of energy and a local quadratic inequality. -/

noncomputable section
namespace Thomson18
open Finset

def LocalGap (X : Configuration) : Prop :=
  ∀ Y : Configuration, Admissible Y → Near X Y →
    ∃ Q : Point ≃ₗᵢ[ℝ] Point, (∑ i, ‖Q (Y i) - X i‖^2)/800 ≤ energy Y - energy X

def Optimal (X : Configuration) : Prop :=
  ∀ Y : Configuration, Admissible Y →
    energy X ≤ energy Y ∧ (energy Y = energy X ↔ Congruent X Y)

theorem congruent_of_displacement {X Z : Configuration} (σ : Equiv.Perm Label)
    (Q : Point ≃ₗᵢ[ℝ] Point) (hd : (∑ i, ‖Q ((Z ∘ σ) i) - X i‖^2) / 800 ≤ 0) :
    Congruent X Z :=
  let d := fun i => ‖Q ((Z ∘ σ) i) - X i‖^2
  have hnonneg : ∀ i ∈ (univ : Finset Label), 0 ≤ d i := fun i _ => sq_nonneg _
  have hzero : ∑ i, d i = 0 :=
    le_antisymm (by linarith only [show (∑ i, d i)/800 ≤ 0 from hd]) (sum_nonneg hnonneg)
  have hz : ∀ i, Q (Z (σ i)) = X i := fun i =>
    sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((sum_eq_zero_iff_of_nonneg hnonneg).mp hzero i (mem_univ i))))
  ⟨σ.symm,Q.symm,fun i => Q.eq_symm_apply.mpr (by simpa using hz (σ.symm i))⟩

theorem minimizing_congruent {X : Configuration} (ha : Admissible X) (hu : energy X ≤ U)
    (hc : CenterBound X) (hl : Localization) (hg : LocalGap X)
    {Z : Configuration} (hz : minimizes Z) : Congruent X Z :=
  let ⟨σ, hn⟩ := localized_minimizer hl ha hu hc hz
  let ⟨Q, hD⟩ := hg (Z ∘ σ) (perm_adm hz.1 σ) hn
  have he := (perm_energy Z σ).trans_le (hz.2 X ha)
  congruent_of_displacement σ Q (hD.trans (sub_nonpos.mpr he))

theorem optimal_of_gap {X : Configuration} (ha : Admissible X) (hu : energy X ≤ U)
    (hc : CenterBound X) (hl : Localization) (hg : LocalGap X) : Optimal X :=
  let ⟨Z, hz⟩ := exists_minimizer X ha
  have equal : energy Z = energy X := energy_congruent (minimizing_congruent ha hu hc hl hg hz)
  have bound : ∀ Y, Admissible Y → energy X ≤ energy Y :=
    fun Y hY => equal.symm.trans_le (hz.2 Y hY)
  fun Y hY => ⟨bound Y hY,
    fun he => minimizing_congruent ha hu hc hl hg ⟨hY, fun W hW => he.trans_le (bound W hW)⟩,
    energy_congruent⟩

theorem digits_le_upper {e : ℝ}
    (he : StrictDigits e
      1200844674474923186430879863802260987762809341873729040434494099583336579326092259505532346126945306232 100) :
    e ≤ U :=
  have hi := he.2
  by norm_num [U] at hi ⊢; linarith only [hi]

end Thomson18
