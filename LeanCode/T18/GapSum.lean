import T18.GapPair

/-! Summing the local estimate over the unordered pairs (§10.3). -/
noncomputable section
namespace Thomson18.Gap
open scoped RealInnerProductSpace
open Finset

private def cut (f : Label → Label → ℝ) (i j : Label) :=
  if i < j then f i j + f j i else 0

private theorem cut_identity (f : Label → Label → ℝ) :
    (∑ i, ∑ j, cut f i j) + ∑ i, f i i = ∑ i, ∑ j, f i j :=
  let eq' : ∀ i j, cut f i j + cut f j i + (if i = j then 2*f i j else 0) =
      f i j + f j i := fun i j =>
    (lt_trichotomy i j).elim (fun h => by simp [cut, h, h.not_gt, h.ne])
      (fun h => h.elim (fun e => by simp [cut, e, two_mul])
        (fun h => by simp [cut, h, h.not_gt, h.ne', add_comm]))
  let e := sum_congr (s₁ := univ) rfl fun i _ =>
      sum_congr (s₁ := univ) rfl fun j _ => eq' i j
  let e' : (∑ i, ∑ j, cut f i j) + (∑ i, ∑ j, cut f j i) + 2*∑ i, f i i =
      (∑ i, ∑ j, f i j) + ∑ i, ∑ j, f j i := by
    simpa only [sum_add_distrib, sum_ite_eq, mem_univ, if_true, mul_sum] using e
  let c₁ := sum_comm (s := univ) (t := univ) (f := cut f)
  let c₂ := sum_comm (s := univ) (t := univ) (f := f)
  by linarith only [e', c₁, c₂]

/-- The directed tangent term minus the directed fourth-order charge. -/
private def charge (X d : Configuration) (i j : Label) : ℝ :=
  (‖X i - X j‖⁻¹)^3 * (⟪X j, d i⟫ - ⟪X i, X j⟫ * ⟪X i, d i⟫) -
    120 * ‖d i‖^2 * ‖d j‖^2

private theorem charge_total {X : Configuration} (hs : Stationary X) (d : Configuration) :
    ∑ i, ∑ j, charge X d i j = -120 * (∑ i, ‖d i‖^2)^2 :=
  let f := fun i j => (‖X i - X j‖⁻¹)^3 * (⟪X j, d i⟫ - ⟪X i, X j⟫ * ⟪X i, d i⟫)
  let ht : ∀ i, ∑ j, f i j = 0 := fun i => by
    simpa only [f, sum_inner, real_inner_smul_left, inner_sub_left, inner_zero_left]
      using congrArg (fun v : Point => ⟪v, d i⟫) (hs i)
  calc
    _ = ∑ i, ((∑ j, f i j) - ∑ j, 120 * ‖d i‖^2 * ‖d j‖^2) :=
      sum_congr rfl fun i _ => sum_sub_distrib (f i) (fun j => 120 * ‖d i‖^2 * ‖d j‖^2)
    _ = _ := by simp only [ht, zero_sub, sum_neg_distrib, ← mul_sum, ← sum_mul,
      neg_mul, sq (∑ i, ‖d i‖^2), mul_assoc]

private theorem charge_diag {X d : Configuration}
    (hx : Admissible X) (hz : Admissible (X+d)) :
    ∑ i, charge X d i i = -(480 * ∑ i, ⟪X i,d i⟫^2) :=
  let he : ∀ i, ⟪X i,d i⟫ = -‖d i‖^2/2 := fun i => radial (hx.2 i) (hz.2 i)
  calc
    _ = ∑ i, -(480 * ⟪X i,d i⟫^2) := sum_congr rfl fun i _ => by
      simp [charge, he]
      ring
    _ = _ := by rw [sum_neg_distrib, mul_sum]

private theorem charge_cut {X d : Configuration}
    (hx : Admissible X) (hz : Admissible (X+d)) (hs : Stationary X) :
    ∑ i, ∑ j, cut (charge X d) i j =
      480 * (∑ i, ⟪X i,d i⟫^2) - 120 * (∑ i, ‖d i‖^2)^2 := by
  linarith only [cut_identity (charge X d), charge_total hs d, charge_diag hx hz]

private def Hpair (X d : Configuration) (i j : Label) : ℝ :=
  (⟪d i, d j⟫ - ⟪X i, X j⟫/2 * (‖d i‖^2 + ‖d j‖^2)) / ‖X i - X j‖^3 +
    b ⟪X i, X j⟫ ‖X i - X j‖ * (⟪X i, d j⟫ + ⟪X j, d i⟫)^2

private theorem radius_pair {d : Configuration} (hr : ∑ i, ‖d i‖^2 ≤ (1/80:ℝ)^2)
    {i j : Label} (h : i ≠ j) : ‖d i‖^2 + ‖d j‖^2 ≤ (1/80:ℝ)^2 :=
  calc
    _ = ∑ k ∈ ({i,j} : Finset Label), ‖d k‖^2 := by rw [sum_pair h]
    _ ≤ ∑ k, ‖d k‖^2 := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := hr

private theorem charged_pair {X d : Configuration} (hx : Admissible X)
    (hz : Admissible (X+d)) (hr : ∑ i, ‖d i‖^2 ≤ (1/80:ℝ)^2)
    {i j : Label} (h : i < j) :
    Hpair X d i j + (charge X d i j + charge X d j i) ≤
      ‖(X+d) i - (X+d) j‖⁻¹ - ‖X i - X j‖⁻¹ :=
  let hi := radial (x := X i) (d := d i) (hx.2 i) (hz.2 i)
  let hj := radial (x := X j) (d := d j) (hx.2 j) (hz.2 j)
  let hp := pair_support (d := d i) (e := d j) (hx.2 i) (hx.2 j) (hz.2 i) (hz.2 j)
      (hx.1.ne h.ne) (hz.1.ne h.ne) (radius_pair hr h.ne)
  calc
    _ = (⟪X i,d j⟫ + ⟪X j,d i⟫ + ⟪d i,d j⟫) / ‖X i-X j‖^3 +
          b ⟪X i,X j⟫ ‖X i-X j‖ * (⟪X i,d j⟫ + ⟪X j,d i⟫)^2 -
          240*(‖d i‖^2 * ‖d j‖^2) := by
      simp only [Hpair, charge, hi, hj, real_inner_comm (X i) (X j), norm_sub_rev (X j) (X i)]
      ring
    _ ≤ _ := (sub_le_sub_left (mul_le_mul_of_nonneg_left (inner_sq_bound (d i) (d j))
      (show (0:ℝ) ≤ 240 by norm_num)) _).trans hp


private theorem all_pairs {X d : Configuration} (hx : Admissible X)
    (hz : Admissible (X+d)) (hr : ∑ i, ‖d i‖^2 ≤ (1/80:ℝ)^2) :
    (∑ i, ∑ j, if i < j then Hpair X d i j else 0) +
    (∑ i, ∑ j, cut (charge X d) i j) ≤ energy (X+d) - energy X :=
  let he : ∀ i j : Label, (if i < j then Hpair X d i j else 0) + cut (charge X d) i j ≤
      (if i < j then ‖(X+d) i - (X+d) j‖⁻¹ else 0) -
      (if i < j then ‖X i - X j‖⁻¹ else 0) :=
    fun i j => if h : i < j then
      by simpa only [cut, if_pos h] using charged_pair hx hz hr h
    else by simp only [cut, if_neg h, add_zero, sub_zero, le_refl]
  by simpa only [energy, sum_add_distrib, sum_sub_distrib] using
    (sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => he i j)

private theorem final_arithmetic {D P T S E : ℝ} (hd : 0 ≤ D) (hr : D ≤ (1/80)^2)
    (hH : D/50 ≤ P + 480*T) (hs : S = 480*T - 120*D^2) (he : P + S ≤ E) :
    D / 800 ≤ E := by
  nlinarith only [mul_nonneg hd (sub_nonneg.mpr hr), hH, hs, he]

/-- Proposition 10.3 on the gauge slice. -/
theorem aligned_gap {X d : Configuration}
    (hx : Admissible X) (hz : Admissible (X+d)) (hs : Stationary X) (hH : Coercive X)
    (hg : Gauge X d) (hr : ∑ i, ‖d i‖^2 ≤ (1/80:ℝ)^2) :
    (∑ i, ‖d i‖^2)/800 ≤ energy (X+d) - energy X :=
  final_arithmetic (sum_nonneg fun _ _ => sq_nonneg _) hr
    (hH d hg) (charge_cut hx hz hs) (all_pairs hx hz hr)

end Thomson18.Gap

