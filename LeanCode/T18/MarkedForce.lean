import T18.MarkedPositive
import T18.GraphBoundsDefs

/-! The opening, normal and count terms in the marked-anchor test sum to zero. -/
namespace Thomson18.Marked
open scoped RealInnerProductSpace
open Finset
noncomputable section

open Queue
open scoped Classical

def rest (i j : Label) := (univ.erase i).erase j

theorem mem_rest {i j k : Label} : k ∈ rest i j ↔ i ≠ k ∧ j ≠ k := by
  simp [rest, and_comm, ne_comm]

theorem rest_card {i j : Label} (h : i ≠ j) : (rest i j).card = 16 :=
  let h' : j ∈ (univ : Finset Label).erase i := mem_erase.mpr ⟨h.symm, mem_univ _⟩
  by simp only [rest, card_erase_of_mem h', card_erase_of_mem (mem_univ i),
    card_univ, Fintype.card_fin, Label]

theorem rest_const {i j : Label} (h : i ≠ j) (a : ℝ) :
    ∑ _ ∈ rest i j, a/16 = a := by
  simp only [sum_const, rest_card h, nsmul_eq_mul, Nat.cast_ofNat]
  ring

def opening (Y : Configuration) (i j k : Label) : ℝ :=
  (‖Y i - Y k‖⁻¹)^3 * tangentProduct Y i j k

private theorem directed_sum {Y : Configuration} (hy : Admissible Y) (hs : Gap.Stationary Y)
    {i j : Label} (h : i ≠ j) :
    (∑ k ∈ rest i j, opening Y i j k) + (1+⟪Y i,Y j⟫)*‖Y i - Y j‖⁻¹/2 = 0 :=
  let h' : j ∈ (univ : Finset Label).erase i := mem_erase.mpr ⟨h.symm, mem_univ _⟩
  (congrArg ((∑ k ∈ rest i j, opening Y i j k) + ·) (force_diag hy h).symm).trans
    ((sum_erase_add _ (opening Y i j) h').trans (directed_force hs i j))

theorem opening_sum {Y : Configuration} (hy : Admissible Y) (hs : Gap.Stationary Y)
    {i j : Label} (h : i ≠ j) :
    ∑ k ∈ rest i j, (opening Y i j k + opening Y j i k +
      ((1+⟪Y i,Y j⟫) * ‖Y i-Y j‖⁻¹)/16) = 0 :=
  let h₁ := directed_sum hy hs h
  let h₂ : (∑ k ∈ rest i j, opening Y j i k) +
      (1+⟪Y i,Y j⟫)*‖Y i-Y j‖⁻¹/2 = 0 := by
    simpa only [rest, show (univ.erase j).erase i = (univ.erase i).erase j from erase_right_comm, real_inner_comm (Y i) (Y j),
      norm_sub_rev (Y j) (Y i)] using directed_sum hy hs h.symm
  by
    rw [sum_add_distrib, sum_add_distrib, rest_const h]
    linarith only [h₁,h₂]

private theorem normal_one {Y : Configuration} (hs : Gap.Stationary Y)
    {i j : Label} {n : Point} (hi : ⟪n,Y i⟫ = 0) (hj : ⟪n,Y j⟫ = 0) :
    ∑ k ∈ rest i j, (‖Y i-Y k‖⁻¹)^3 * ⟪n,Y k⟫ = 0 :=
  calc
    _ = ∑ k, (‖Y i-Y k‖⁻¹)^3 * ⟪n,Y k⟫ :=
      sum_subset (subset_univ _) fun k _ hk =>
        (not_and_or.mp (mt mem_rest.mpr hk)).elim
          (fun h => by simp [← not_not.mp h,hi])
          (fun h => by simp [← not_not.mp h,hj])
    _ = 0 := by simpa [hi] using stationary_projection hs i n

theorem normal_sum {Y : Configuration} (hs : Gap.Stationary Y)
    {i j : Label} {n : Point} (hi : ⟪n,Y i⟫ = 0) (hj : ⟪n,Y j⟫ = 0) :
    ∑ k ∈ rest i j, (((‖Y i-Y k‖⁻¹)^3 + (‖Y j-Y k‖⁻¹)^3) * ⟪n,Y k⟫) = 0 :=
  let h₁ := normal_one hs hi hj
  let h₂ : ∑ k ∈ rest i j, (‖Y j-Y k‖⁻¹)^3 * ⟪n,Y k⟫ = 0 := by
    simpa only [rest, show (univ.erase j).erase i = (univ.erase i).erase j from erase_right_comm] using normal_one hs hj hi
  by simp only [add_mul, sum_add_distrib, h₁, h₂, zero_add]

def countTerm (Y : Configuration) (i j k : Label) : ℝ :=
  if k ∈ both Y i j then 1 else 0

theorem count_sum {Y : Configuration} {i j : Label} (h : i ≠ j)
    {m : ℕ} (hc : (both Y i j).card = m) :
    ∑ k ∈ rest i j, (countTerm Y i j k - (m:ℝ)/16) = 0 :=
  let hsub : both Y i j ⊆ rest i j := fun _ hk =>
    let hp := (mem_filter.mp hk).2
    mem_rest.mpr ⟨hp.1.1,hp.2.1⟩
  let he : (rest i j).filter (fun k => k ∈ both Y i j) = both Y i j :=
    Finset.ext fun _ => mem_filter.trans
      ⟨fun h => h.2, fun h => ⟨hsub h,h⟩⟩
  by simp only [sum_sub_distrib, rest_const h, countTerm, ← sum_filter, he, sum_const,
    nsmul_eq_mul, mul_one, hc, sub_self]

def correction (r : Fin 19) (Y : Configuration) (n : Point) (i j k : Label) : ℝ :=
  let d := endpoint r
  ((d.opening : ℝ)/2^52) * (opening Y i j k + opening Y j i k +
    ((1+⟪Y i,Y j⟫)*‖Y i-Y j‖⁻¹)/16) +
  ((d.normal : ℝ)/2^52 * d₀ r * Real.sqrt (1-⟪Y i,Y j⟫^2)) *
    (((‖Y i-Y k‖⁻¹)^3 + (‖Y j-Y k‖⁻¹)^3) * ⟪n,Y k⟫) +
  ((d.charge : ℝ)/2^52) * (countTerm Y i j k - (d.common:ℝ)/16)

theorem correction_sum (r : Fin 19) {Y : Configuration} (hy : Admissible Y)
    (hs : Gap.Stationary Y) {i j : Label} (h : i ≠ j) {n : Point}
    (hi : ⟪n,Y i⟫ = 0) (hj : ⟪n,Y j⟫ = 0)
    (hc : (both Y i j).card = (endpoint r).common) :
    ∑ k ∈ rest i j, correction r Y n i j k = 0 := by
  simp only [correction, sum_add_distrib, ← mul_sum, opening_sum hy hs h,
    normal_sum hs hi hj, count_sum h hc, mul_zero, add_zero]
end
end Thomson18.Marked

