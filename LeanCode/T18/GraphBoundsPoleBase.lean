import T18.GraphBoundsPoleFeatures
import T18.GraphBoundsPoleCost
noncomputable section
namespace Thomson18.Crossing.Star
open Finset CAP.Wsos CAP.ThreePoint
open scoped RealInnerProductSpace

open Labelled

def radial_tests (d : Bool) : Prop :=
  ∀ p : Fin 3, ∀ r : ℝ, 0.512 ≤ r^2 → 0 ≤ r → r ≤ 2 →
    let t := 1-r^2/2
    r*radial d p t ≤ bill d p t ∧
    r^3 * (cube d t - err d) ≤ 1 ∧ 1 ≤ r^3 * (cube d t + err d)

def Posted (d : Bool) (Y : Configuration) : Prop :=
  ∀ i j, i ≠ j → ⟪Y i,Y j⟫ ∈ interval d (pair d i j)

private theorem classes : ∀ d (i j : Label), i ≠ j →
    (i = 0 ∧ j ≠ 0 ∧ (pair d i j = 0 ∨ pair d i j = 1)) ∨
    (j = 0 ∧ i ≠ 0 ∧ (pair d i j = 0 ∨ pair d i j = 1)) ∨
    (i ≠ 0 ∧ j ≠ 0 ∧ pair d i j = 2) := by decide +kernel

theorem price_bill (d : Bool) (i j : Label) (hn : i ≠ j) (t : ℝ) :
    bill d (pair d i j) t =
    1+(1+t)/2*(weight d i j t + weight d j i t) := by
  rw [bill,weight,weight,lin,lin,pair_symm d j i]
  rcases classes d i j hn with ⟨h₁,h₂,h₃|h₃⟩|⟨h₁,h₂,h₃|h₃⟩|⟨h₁,h₂,h₃⟩ <;>
    rw [h₃] <;> simp only [h₁, h₂, ite_true, ite_false, show (0:Fin 3) ≠ 2 by decide, show (1:Fin 3) ≠ 2 by decide, show (2:Fin 3) ≠ 0 by decide, show (2:Fin 3) ≠ 1 by decide, zero_ne_one,one_ne_zero] <;> ring

variable {d : Bool} {Y : Configuration}

theorem dot_lower (ha : Admissible Y) (i j : Label) : -1 ≤ ⟪Y i,Y j⟫ := by
  simpa only [ha.2,one_mul] using neg_le_of_abs_le (abs_real_inner_le_norm (Y i) (Y j))

theorem dot_upper (hb : Posted d Y) {i j : Label} (hn : i ≠ j) : ⟪Y i,Y j⟫ ≤ 0.744 :=
  (hb i j hn).2.trans (by unfold hi; split <;> norm_num)

theorem coord_bound (ha : Admissible Y) (hb : Posted d Y) {i j : Label} (hn : i ≠ j) :
    |coord ⟪Y i,Y j⟫| ≤ 1 := by
  unfold coord
  have hh : (0:ℝ) < 1 + 0.744 := by norm_num
  exact abs_le.mpr ⟨(le_div_iff₀ hh).mpr (by linarith only [dot_lower ha i j]), (div_le_iff₀ hh).mpr (by linarith only [dot_upper hb hn])⟩

structure Panel (d : Bool) (Y : Configuration) : Prop where
  adm : Admissible Y
  boxes : Posted d Y
  pair_bound : ∀ i j, i ≠ j →
    radial d (pair d i j) ⟪Y i,Y j⟫ ≤ bill d (pair d i j) ⟪Y i,Y j⟫ * ‖Y i-Y j‖⁻¹
  derivative : ∀ i j, i ≠ j →
    |cube d ⟪Y i,Y j⟫ - (‖Y i-Y j‖⁻¹)^3| ≤ err d

theorem panel (ha : Admissible Y) (hb : Posted d Y) (hr : radial_tests d) : Panel d Y :=
  have ht (i j : Label) : 1-‖Y i-Y j‖^2/2 = ⟪Y i,Y j⟫ := by
    rw [norm_sub_sq_real,ha.2,ha.2]; ring
  have hp (i j : Label) (h : i ≠ j) : 0 < ‖Y i-Y j‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (ha.1.ne h))
  have hv (i j : Label) (h : i ≠ j) := hr (pair d i j) ‖Y i-Y j‖
    (by linarith only [ht i j,dot_upper hb h]) (hp i j h).le
    ((norm_sub_le _ _).trans (by norm_num [ha.2]))
  ⟨ha,hb,fun i j h =>
    have hv' := (hv i j h).1
    by rw [ht i j] at hv'
       rw [← div_eq_mul_inv,le_div_iff₀ (hp i j h),mul_comm]; exact hv',
   fun i j h =>
    have h₁ := (hv i j h).2.1
    have h₂ := (hv i j h).2.2
    have hh := pow_pos (hp i j h) 3
    have e : ‖Y i-Y j‖^3 * (‖Y i-Y j‖⁻¹)^3 = 1 := by rw [inv_pow,mul_inv_cancel₀ hh.ne']
    have h₃ := le_of_mul_le_mul_left (h₁.trans_eq e.symm) hh
    have h₄ := le_of_mul_le_mul_left (e.trans_le h₂) hh
    by rw [ht i j] at h₃ h₄
       exact abs_le.mpr ⟨by linarith only [h₄],by linarith only [h₃]⟩⟩

end Thomson18.Crossing.Star

