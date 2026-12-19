import T18.GraphBoundsDomains
import T18.GraphBoundsZonal
import T18.GraphBoundsShares

/-! Real deduction from the three univariate inequalities per pair
class. Only the chord-interval tests are parameters of this module. -/
noncomputable section
namespace Thomson18.Crossing.Price
open scoped RealInnerProductSpace
open CAP.Wsos CAP.ThreePoint Finset

open Labelled

def chord (t : ℝ) := Real.sqrt (2 - 2*t)

def weight (i j : Label) (t : ℝ) := actor (marked i) (kind i j) t

def bill (i j : Label) (t : ℝ) := 1 + (1+t)/2 * (weight i j t + weight j i t)

/-- Univariate interval test, evaluated at the same chord in all three inequalities. -/
def RadialTests : Prop :=
  ∀ i j : Label, i ≠ j → ∀ t ∈ interval (kind i j),
    let p := kind i j
    let r := chord t
    r * radial p t ≤ bill i j t ∧
    r^3 * (cube p t - err p) ≤ 1 ∧ 1 ≤ r^3 * (cube p t + err p)

theorem chord_dot {Y : Configuration} (ha : Admissible Y) (i j : Label) :
    chord ⟪Y i,Y j⟫ = ‖Y i-Y j‖ :=
  have he : 2 - 2*⟪Y i,Y j⟫ = ‖Y i-Y j‖^2 := by
    rw [norm_sub_sq_real,ha.2,ha.2]; ring
  by rw [chord,he,Real.sqrt_sq (norm_nonneg _)]

private theorem cube_bound {x r d : ℝ} (hr : 0 < r)
    (h₁ : r^3 * (x-d) ≤ 1) (h₂ : 1 ≤ r^3 * (x+d)) :
    |x - (r⁻¹)^3| ≤ d :=
  have h : 0 < r^3 := pow_pos hr 3
  have e : r^3 * (r⁻¹)^3 = 1 := by rw [inv_pow,mul_inv_cancel₀ h.ne']
  have l := le_of_mul_le_mul_left (h₁.trans_eq e.symm) h
  have u := le_of_mul_le_mul_left (e.trans_le h₂) h
  abs_le.mpr ⟨by linarith only [u],by linarith only [l]⟩

structure Panel (Y : Configuration) : Prop where
  adm : Admissible Y
  boxes : ∀ i j : Label, i ≠ j → ⟪Y i,Y j⟫ ∈ interval (kind i j)
  pair : ∀ i j : Label, i ≠ j → radial (kind i j) ⟪Y i,Y j⟫ ≤ bill i j ⟪Y i,Y j⟫ * ‖Y i-Y j‖⁻¹
  derivative : ∀ i j : Label, i ≠ j →
    |cube (kind i j) ⟪Y i,Y j⟫ - (‖Y i-Y j‖⁻¹)^3| ≤ err (kind i j)

theorem panel {Y : Configuration} (ha : Admissible Y) (hc : Cap Y)
    (hg : geom Y) (ht : RadialTests) : Panel Y :=
  have hb : ∀ i j : Label, i ≠ j → ⟪Y i,Y j⟫ ∈ interval (kind i j) :=
    fun _ _ hn => inside_pair ha hc hg hn
  have hr : ∀ i j : Label, i ≠ j → 0 < ‖Y i-Y j‖ :=
    fun _ _ hn => norm_pos_iff.mpr (sub_ne_zero.mpr (ha.1.ne hn))
  ⟨ha,hb,fun i j hn =>
    have h₁ := (ht i j hn _ (hb i j hn)).1
    (mul_le_mul_iff_right₀ (hr i j hn)).mp
      (by rw [mul_left_comm ‖Y i-Y j‖ (bill i j ⟪Y i,Y j⟫),mul_inv_cancel₀ (hr i j hn).ne',mul_one]
          simpa only [chord_dot ha] using h₁),
    fun i j hn =>
      have h := (ht i j hn _ (hb i j hn)).2
      cube_bound (hr i j hn)
        (by simpa only [chord_dot ha] using h.1)
        (by simpa only [chord_dot ha] using h.2)⟩

def zonalAt (i j : Label) (t : ℝ) :=
  ∑ l : Label, Labelled.gram (zmat l) 48 i j * Zonal.P (l.val+1) t

def portion (i j : Label) (t : ℝ) :=
  radial (kind i j) t - charge (kind i j) t -
    kernel i j j t t 1 - kernel j i i t t 1 - 2 * zonalAt i j t

def offered (i j k : Label) (t : ℝ) :=
  share (portion i j t) (fun z => poly (free (kind i j) z) (scale (kind i j) t))
    (kind i j) (typ i j k)

def sharesY (Y : Configuration) (i j k : Label) := offered i j k ⟪Y i,Y j⟫

set_option maxHeartbeats 800000 in
theorem total_share (Y : Configuration) (i j : Label) (hn : i ≠ j) :
    (∑ k, if i ≠ k ∧ j ≠ k then sharesY Y i j k else 0) = portion i j ⟪Y i,Y j⟫ :=
  share_exact i j hn (portion i j ⟪Y i,Y j⟫)
    (fun z => poly (free (kind i j) z) (scale (kind i j) ⟪Y i,Y j⟫))

def net (Y : Configuration) := adjusted Y (roots Y) (action Y)

theorem net_nonneg {Y : Configuration} (ha : Admissible Y) (hs : Gap.Stationary Y)
    (i : Label) : 0 ≤ ∑ j, ∑ k, net Y i j k :=
  by simpa only [net,adjusted,sum_sub_distrib,force_zero hs,sub_zero] using roots_nonneg ha i

theorem net_zero (Y : Configuration) (i : Label) : net Y i i i = 0 :=
  sub_eq_zero.mpr ((roots_coin Y i i).1.trans (force_coincident Y (action Y) i i).1.symm)

theorem net_pair {Y : Configuration} (ha : Admissible Y) {i j : Label} (hn : i ≠ j) :
    diagonal (net Y) i j =
      kernel i j j ⟪Y i,Y j⟫ ⟪Y i,Y j⟫ 1 + kernel j i i ⟪Y i,Y j⟫ ⟪Y i,Y j⟫ 1 -
      ((weight i j ⟪Y i,Y j⟫ + weight j i ⟪Y i,Y j⟫) *
          ((1 + ⟪Y i,Y j⟫) * ‖Y i-Y j‖⁻¹ / 2)) := by
  simp only [diagonal,net,adjusted,(roots_coin Y i j).1,(roots_coin Y i j).2,
    (roots_coin Y j i).1,(roots_coin Y j i).2,(force_coincident Y (action Y) i j).1,
    (force_coincident Y (action Y) i j).2,(force_coincident Y (action Y) j i).1,
    (force_coincident Y (action Y) j i).2,roots_diag ha,force_pair ha _ hn,
    force_pair ha _ hn.symm,action,weight,norm_sub_rev (Y j) (Y i),real_inner_comm (Y i) (Y j)] <;> ring

theorem pair_control {Y : Configuration} (hs : Panel Y)
    (i j : Label) (hn : i ≠ j) :
    K (net Y) (sharesY Y) (zonal Y) (adjustment Y) i j ≤ ‖Y i-Y j‖⁻¹ + 0 :=
  have hp := hs.pair i j hn
  by
    rw [K,allocated,total_share _ _ _ hn,net_pair hs.adm hn,portion, adjustment]
    simp only [bill,zonal,zonalAt] at hp ⊢
    linarith only [hp]


end Thomson18.Crossing.Price

