import T18.MarkedForms
import T18.MarkedTransfer
import T18.MarkedBands

/-! The single-endpoint estimate and interpolation at actual products. -/
namespace Thomson18.Marked
open scoped RealInnerProductSpace
open Finset
noncomputable section

open Queue CAP.ThreePoint Labelled

def ordinary (r : Fin 19) (Y : Configuration) (a b : Label) (θ : Angle) : Triple :=
  slack r Y (collapse (full r Y a b θ)) (leg r Y)

def special (r : Fin 19) (Y : Configuration) (n : Point) (a b : Label) (θ : Angle) (k : Label) :=
  ordinary r Y a b θ a b k + (816 * τ r)/16 + correction r Y n a b k +
    augmentation (full r Y a b θ) a b k

theorem endpoint_estimate (r : Fin 19) {Y : Configuration} (hy : Admissible Y)
    (hs : Gap.Stationary Y) {a b : Label} (h : a ≠ b) {n : Point}
    (ha : ⟪n,Y a⟫ = 0) (hb : ⟪n,Y b⟫ = 0)
    (hc : (both Y a b).card = (endpoint r).common)
    (θ : Angle) (ho : ∀ i j k, Distinct3 i j k → 0 ≤ ordinary r Y a b θ i j k) :
    ∑ k ∈ rest a b, special r Y n a b θ k ≤ energy Y - 816*b₀ r :=
  let s := full r Y a b θ
  let z := leg r Y
  let hf : ∀ i j k, s i j k = s i k j := full_symm _ _ _ _ _
  let hz : ∀ i j, z i j = z j i :=
    fun i j => by simp only [z, leg, real_inner_comm (Y i) (Y j)]
  let hC : ∀ i, 0 ≤ ∑ j, ∑ k, collapse s i j k :=
    fun i => (full_positive r hs a b θ i).trans_eq (collapse_sum s i).symm
  let hA := augmentation_sum h hf (fun i hi hj => full_unmarked r Y θ hi hj)
  let ht := hit_bound r Y (collapse_symm hf) hz a b ho
  let he := marked_compare (Y := Y) h r (collapse s) (share Y (collapse s) z)
    z (ordinary r Y a b θ a b) hC (leg_nonneg r hy) ht (share_alloc _ _ _)
  calc
    _ = (∑ k ∈ rest a b, ordinary r Y a b θ a b k) + 816*τ r -
        ∑ i, collapse s i i i := by
      simp only [special, sum_add_distrib, rest_const h, correction_sum r hy hs h ha hb hc,
        add_zero, sub_eq_add_neg, ← hA, s]
    _ ≤ _ := he

theorem interpolated_exclusion {Y : Configuration} (hy : Admissible Y)
    (hs : Gap.Stationary Y) (hu : energy Y ≤ U) {a b : Label}
    (h : a ≠ b) {n : Point} (ha : ⟪n,Y a⟫ = 0) (hb : ⟪n,Y b⟫ = 0)
    (θ : Angle)
    (ho : ∀ r, (endpoint r).common = (both Y a b).card →
      ∀ i j k, Distinct3 i j k → 0 ≤ ordinary r Y a b θ i j k)
    (hm : ∀ p q, Adjacent (both Y a b).card p q → t₀ p ≤ ⟪Y a,Y b⟫ → ⟪Y a,Y b⟫ ≤ t₀ q →
      ∀ k ∈ rest a b, 0 ≤ blend p q ⟪Y a,Y b⟫ (special p Y n a b θ k) (special q Y n a b θ k)) :
    ¬ Covered (both Y a b).card ⟪Y a,Y b⟫ :=
  exclude (rest a b) (fun r => special r Y n a b θ) hu
    (fun r hr => endpoint_estimate r hy hs h ha hb hr.symm θ (ho r hr)) hm
end
end Thomson18.Marked

