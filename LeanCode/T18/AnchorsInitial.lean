import T18.AnchorsBase
import T18.AnchorsGain
import T18.GlobalProjection

/-! # C02. Initial Legendre minorant and exclusion of dot products ≥ .824 -/
noncomputable section
namespace Thomson18.Anchors
open Zonal Finset Matrix
open scoped RealInnerProductSpace

theorem pairs_const (c : ℝ) : pairs (fun _ _ => c) = 153 * c :=
  have ht : (18:ℝ)*c + 2 * pairs (fun _ _ => c) = 18 * (18 * c) := by
    simpa [pairs_scale, Label] using pair_trace (fun _ _ => c) (fun _ _ => rfl)
  by linarith only [ht]

theorem ones_psd {ι : Type} [Fintype ι] :
    Matrix.PosSemidef (Matrix.of (fun _ _ : ι => (1:ℝ))) := by
  simpa [vecMulVec] using posSemidef_vecMulVec_self_star (fun _ : ι => (1:ℝ))

variable {X : Configuration}
theorem zonal_lower (ha : Admissible X) (n : ℕ) :
    -9 ≤ pairs (fun i j => P n ⟪X i, X j⟫) :=
  have hp : 0 ≤ 18 + 2 * pairs (fun i j => P n ⟪X i, X j⟫) := by
    simpa [pairs_scale, Label] using projection_pairs (ones_psd (ι := Label)) ha n
  by linarith only [hp]

theorem initial_lower (ha : Admissible X) :
    120.08446745 + 0.0054 <
      pairs (fun i j => initial ⟪X i, X j⟫) + 0.0991695618535 := by
  simp only [initial, pairs_add, pairs_scale, pairs_const]
  linarith only [zonal_lower ha 1, zonal_lower ha 2, zonal_lower ha 3, zonal_lower ha 4,
    zonal_lower ha 5, zonal_lower ha 6, zonal_lower ha 9, zonal_lower ha 10,
    zonal_lower ha 11, zonal_lower ha 12]

theorem chord (ha : Admissible X) (i j : Label) :
    ⟪X i,X j⟫ = 1 - ‖X i-X j‖^2 / 2 := by
  rw [norm_sub_sq_real, ha.2 i, ha.2 j]
  ring

theorem chord_pos (ha : Admissible X) {i j : Label} (hne : i ≠ j) :
    0 < ‖X i-X j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (ha.1.ne hne))

theorem chord_upper (ha : Admissible X) (i j : Label) :
    ‖X i-X j‖ ≤ 2 :=
  (norm_sub_le _ _).trans (by norm_num [ha.2])

theorem normal_price (ha : Admissible X) {i j : Label} (hne : i ≠ j) :
    initial ⟪X i,X j⟫ ≤ ‖X i-X j‖⁻¹ := by
  simpa only [add_zero, ← chord ha] using initial.bound _ (chord_pos ha hne) (chord_upper ha i j)

theorem marked_price (ha : Admissible X) {i j : Label} (hne : i ≠ j)
    (ht : 0.824 ≤ ⟪X i,X j⟫) :
    initial ⟪X i,X j⟫ + 0.0991695618535 ≤ ‖X i-X j‖⁻¹ :=
  have hu : ‖X i-X j‖ ≤ 652335717637 / 1099511627776 := by
    nlinarith only [ht, chord ha i j, norm_nonneg (X i-X j)]
  have hh : initial = gain := rfl
  by simpa only [← chord ha, hh, show (0.0991695618535:ℝ) = 198339123707 / 2000000000000
    from by norm_num] using gain.bound _ (chord_pos ha hne) hu

theorem marked_rejection (ha : Admissible X) {i j : Label} (hij : i < j)
    (ht : 0.824 ≤ ⟪X i,X j⟫) :
    120.08446745 + 0.0054 < energy X :=
  let bump := fun r s : Label => if r = i ∧ s = j then (0.0991695618535:ℝ) else 0
  have keep : ∀ x : Label, (i < x ∧ x = j) ↔ x = j :=
    fun x => ⟨And.right, fun e => ⟨e.symm ▸ hij, e⟩⟩
  have hb : pairs bump = 0.0991695618535 :=
    calc
      _ = ∑ r, if r = i then (0.0991695618535:ℝ) else 0 :=
        sum_congr rfl fun r _ =>
          if e : r = i then by simp [bump, e, ← ite_and, keep]
          else by simp [bump, e]
      _ = _ := by simp
  have hc : ∀ r s : Label, r < s → initial ⟪X r,X s⟫ + bump r s ≤ ‖X r-X s‖⁻¹ :=
    fun r s hrs =>
      if e : r = i ∧ s = j then by simpa [bump, e.1, e.2] using marked_price ha hij.ne ht
      else by simpa [bump, e] using normal_price ha hrs.ne
  (initial_lower ha).trans_le (calc
    _ = pairs (fun r s => initial ⟪X r,X s⟫ + bump r s) := by rw [pairs_add, hb]
    _ ≤ energy X := pairs_le hc)

theorem initial_cap (ha : Admissible X) (he : energy X ≤ 120.08446745) {i j : Label}
    (hne : i ≠ j) : ⟪X i,X j⟫ < 0.824 :=
  lt_of_not_ge (fun ht =>
    have h : 120.08446745 + 0.0054 < energy X :=
      (lt_or_gt_of_ne hne).elim (fun hij => marked_rejection ha hij ht)
        (fun hji => marked_rejection ha hji (ht.trans_eq (real_inner_comm _ _)))
    by linarith only [he, h])

#print axioms initial_cap
end Thomson18.Anchors

