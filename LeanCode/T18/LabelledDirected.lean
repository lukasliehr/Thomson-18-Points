import T18.LabelledSum

/-! The force contribution to a distribution into triples. Each multiplier
belongs to an ordered pair. The second endpoint is summed independently. -/
noncomputable section
namespace Thomson18.Labelled
open Finset CAP.Wsos CAP.ThreePoint
open scoped RealInnerProductSpace

def directed (Y : Configuration) (w : Pair) (i j k : Label) : ℝ :=
  if i ≠ j then w i j * ((‖Y i - Y k‖⁻¹)^3 * tangentProduct Y i j k) else 0

theorem directed_zero {Y : Configuration} (hy : Gap.Stationary Y) (w : Pair) (i j : Label) :
    ∑ k, directed Y w i j k = 0 :=
  have h₁ : ∑ k, (‖Y i - Y k‖⁻¹)^3 * tangentProduct Y i j k = 0 := by
    simpa only [tangentProduct, real_inner_comm (Y i) (Y j),
      mul_comm (⟪Y i, _⟫) (⟪Y i, Y j⟫)] using stationary_projection hy i (Y j)
  by simp only [directed,sum_ite_irrel,← mul_sum,h₁,mul_zero,sum_const_zero,ite_self]

theorem directed_diag {Y : Configuration} (hy : Admissible Y) (w : Pair)
    {i j : Label} (hij : i ≠ j) :
    directed Y w i j j = w i j * ((1 + ⟪Y i,Y j⟫)*‖Y i - Y j‖⁻¹ / 2) := by
  rw [directed,if_pos hij,force_diag hy hij]

theorem directed_cross (Y : Configuration) (w : Pair) {i j k : Label}
    (hij : i ≠ j) (hik : i ≠ k) :
    directed Y w i j k + directed Y w i k j =
      tangentProduct Y i j k * (w i j * (‖Y i-Y k‖⁻¹)^3 + w i k * (‖Y i-Y j‖⁻¹)^3) := by
  simp only [directed,if_pos hij,if_pos hik,tangentProduct_comm Y i j k,
    mul_add,mul_comm,mul_left_comm]

/-- Symmetrize each mixed term at fixed root so the factor two in
the triple formula restores both directed multipliers. -/
def force (Y : Configuration) (w : Pair) (i j k : Label) : ℝ :=
  (directed Y w i j k + directed Y w i k j)/2

theorem force_zero {Y : Configuration} (hy : Gap.Stationary Y) (w : Pair) (i : Label) :
    ∑ j, ∑ k, force Y w i j k = 0 :=
  have hz : ∑ j, ∑ k, directed Y w i j k = 0 := sum_eq_zero fun j _ => directed_zero hy w i j
  have hf : ∑ j, ∑ k, directed Y w i k j = 0 := sum_comm.trans hz
  by simp only [force,← sum_div, sum_add_distrib, hz, hf, add_zero, zero_div]

theorem force_coincident (Y : Configuration) (w : Pair) (i j : Label) :
    force Y w i i j = 0 ∧ force Y w i j i = 0 :=
  by simp [force, directed]

theorem force_pair {Y : Configuration} (hy : Admissible Y) (w : Pair)
    {i j : Label} (hij : i ≠ j) :
    force Y w i j j = w i j * ((1 + ⟪Y i,Y j⟫)*‖Y i - Y j‖⁻¹ / 2) :=
  by rw [force, directed_diag hy w hij]; ring

theorem force_cross (Y : Configuration) (w : Pair) {i j k : Label}
    (hij : i ≠ j) (hik : i ≠ k) :
    2 * force Y w i j k =
      tangentProduct Y i j k * (w i j * (‖Y i-Y k‖⁻¹)^3 + w i k * (‖Y i-Y j‖⁻¹)^3) :=
  by rw [force, directed_cross Y w hij hik]; ring

def adjusted (Y : Configuration) (s : Triple) (w : Pair) (i j k : Label) :=
  s i j k - force Y w i j k

/-- Equation (5) with lower radial allocations and arbitrary further charges
whose total is nonnegative. All triples here are ordered. -/
theorem distribution {Y : Configuration} (hy : Gap.Stationary Y)
    (s share c charge : Triple) (z w : Pair)
    (hs : ∀ i, 0 ≤ ∑ j, ∑ k, s i j k)
    (h0 : ∀ i, s i i i = 0)
    (hz : 0 ≤ ∑ i, ∑ j, z i j)
    (hc : ∀ i j k, Distinct3 i j k →
      c i j k + charge i j k ≤ tri (adjusted Y s w) share i j k)
    (hcharge : 0 ≤ dsum3 charge)
    (hk : ∀ i j, i ≠ j →
      allocated (adjusted Y s w) share i j + 2 * z i j ≤ ‖Y i - Y j‖⁻¹) :
    dsum3 c / 6 - trace z ≤ energy Y :=
  have hR : ∀ i, 0 ≤ ∑ j, ∑ k, adjusted Y s w i j k :=
    fun i => by simpa only [adjusted,sum_sub_distrib,force_zero hy,sub_zero] using hs i
  have hD : ∀ i, adjusted Y s w i i i = 0 :=
    fun i => sub_eq_zero.mpr ((h0 i).trans (force_coincident Y w i i).1.symm)
  have hK : ∀ i j, i ≠ j → K (adjusted Y s w) share z (fun _ _ => 0) i j ≤ ‖Y i - Y j‖⁻¹ + 0 :=
    fun i j hij => by simpa only [K,sub_zero,add_zero] using hk i j hij
  have h := compare (Y := Y) (share := share) (extra := fun _ _ => 0) (loss := fun _ _ => 0)
    (c := fun i j k => c i j k + charge i j k) hR hz hc hK
  by
    simp only [lower, dsum3_add, hD, sum_const_zero, off_zero, zero_div] at h
    linarith only [h,hcharge]

end Thomson18.Labelled
