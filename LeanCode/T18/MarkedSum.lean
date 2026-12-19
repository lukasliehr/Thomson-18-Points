import T18.MarkedForce
import T18.LabelledDirected

/-! Put the 16 distinguished triples into the six orderings of the Lean4CAP
three-point bound. The endpoint value itself is never interpolated here. -/
namespace Thomson18.Marked
open scoped RealInnerProductSpace
open Finset
noncomputable section

open CAP.ThreePoint CAP.Wsos Labelled

theorem split_triples (f : Triple) :
    dsum3 f = ∑ i, ∑ j, if i ≠ j then ∑ k ∈ rest i j, f i j k else 0 :=
  let hf : ∀ i j, (univ.filter fun k => i ≠ k ∧ j ≠ k) = rest i j := fun i j =>
    Finset.ext fun _ => by simp only [mem_rest, mem_filter, mem_univ, true_and]
  show (∑ i, ∑ j, ∑ k, if Distinct3 i j k then f i j k else 0) = _ from
  sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    if h : i ≠ j then
      calc
        _ = ∑ k, if i ≠ k ∧ j ≠ k then f i j k else 0 :=
          sum_congr rfl fun k _ => if_congr ⟨fun t => t.2, fun t => ⟨h,t⟩⟩ rfl rfl
        _ = ∑ k ∈ rest i j, f i j k := by rw [← sum_filter, hf]
        _ = _ := (if_pos h).symm
    else by simp [Distinct3, not_ne_iff.mp h]

theorem dsum_const (b : ℝ) : dsum3 (fun _ _ _ : Label => b) = 4896*b :=
  let he (i j : Label) :
      (if i ≠ j then ∑ _ ∈ rest i j, b else 0) =
      (if i ≠ j then 16*b else 0) :=
    if h : i ≠ j then by simp [h, rest_card h] else by simp [not_ne_iff.mp h]
  let ht : off (fun _ _ => 16*b) + trace (fun _ _ => 16*b) = ∑ _ : Label, ∑ _ : Label, 16*b :=
    off_total _
  let ht' : off (fun _ _ => 16*b) + 18*(16*b) = 18*(18*(16*b)) := by
    simpa only [trace, sum_const, card_univ, Label, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] using ht
  calc
    _ = off (fun _ _ => 16*b) := by simp only [split_triples, off, he]
    _ = _ := by linarith only [ht']

def pick (a b : Label) (v : Label → ℝ) (i j k : Label) : ℝ :=
  if a = i then (if b = j then v k else 0) else 0

def hits (a b : Label) (v : Label → ℝ) (i j k : Label) : ℝ :=
  let f := pick a b v
  f i j k + f j i k + f i k j + f j k i + f k i j + f k j i

theorem pick_sum {a b : Label} (h : a ≠ b) (v : Label → ℝ) :
    dsum3 (pick a b v) = ∑ k ∈ rest a b, v k :=
  let he (i j : Label) :
      (if i ≠ j then ∑ k ∈ rest i j, pick a b v i j k else 0) =
      (if a = i then (if b = j then ∑ k ∈ rest a b, v k else 0) else 0) :=
    if hi : a = i then
      if hj : b = j then by simp [← hi, ← hj, h, pick]
      else by simp [← hi, hj, pick]
    else by simp [hi, pick]
  by simp only [split_triples, he, sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_univ, if_true]

theorem hits_sum {a b : Label} (h : a ≠ b) (v : Label → ℝ) :
    dsum3 (hits a b v) = 6 * ∑ k ∈ rest a b, v k :=
  let f := pick a b v
  let rev : dsum3 (fun i j k => f k j i) = dsum3 f :=
    (dsum3_swap12 (fun i j k => f k i j)).trans (dsum3_312 f)
  let e := pick_sum h v
  show dsum3 (fun i j k => f i j k + f j i k + f i k j + f j k i + f k i j + f k j i)
      = 6 * ∑ k ∈ rest a b, v k from by
    simp only [dsum3_add, dsum3_swap12 f, dsum3_swap23 f, dsum3_231 f, dsum3_312 f, rev]
    linarith only [show dsum3 f = _ from e]

/-- A comparison for a single endpoint. The trace of the root forms is
allowed to be negative to record the extra contribution at each anchor. -/
theorem marked_compare {a b : Label} (h : a ≠ b) {Y : Configuration} (r : Fin 19)
    (s share : Triple) (z : Pair) (v : Label → ℝ)
    (hs : ∀ i, 0 ≤ ∑ j, ∑ k, s i j k)
    (hz : 0 ≤ ∑ i, ∑ j, z i j)
    (hc : ∀ i j k, Distinct3 i j k →
      b₀ r + τ r + trace z / 816 + hits a b v i j k ≤ tri s share i j k)
    (hk : ∀ i j, i ≠ j → allocated s share i j + 2 * z i j ≤ ‖Y i - Y j‖⁻¹) :
    (∑ k ∈ rest a b, v k) + 816*τ r - (∑ i, s i i i) ≤ energy Y - 816*b₀ r :=
  let c := fun i j k => b₀ r + τ r + trace z / 816 + hits a b v i j k
  let hK : ∀ i j, i ≠ j → K s share z (fun _ _ => 0) i j ≤ ‖Y i - Y j‖⁻¹ + 0 :=
    fun i j hij => by simpa only [K,sub_zero,add_zero] using hk i j hij
  let hl := Labelled.compare (Y := Y) (c := c) (loss := fun _ _ => 0) hs hz hc hK
  let he : dsum3 c = 4896*(b₀ r + τ r + trace z / 816) + 6*(∑ k ∈ rest a b, v k) :=
    (dsum3_add (fun _ _ _ => b₀ r + τ r + trace z / 816) (hits a b v)).trans
      (congrArg₂ (· + ·) (dsum_const _) (hits_sum h v))
  by
    simp only [lower, he, off_zero] at hl
    linarith only [hl]
end
end Thomson18.Marked

