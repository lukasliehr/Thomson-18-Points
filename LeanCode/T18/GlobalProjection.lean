import T18.GlobalFeatures

/-! Section 6.2. The general pairwise price test using the three-term Legendre family. -/
noncomputable section
namespace Thomson18.Zonal
open Finset Matrix
open scoped RealInnerProductSpace

def pairs {R : Type} [AddCommMonoid R] (f : Label → Label → R) : R :=
  ∑ i, ∑ j, if i < j then f i j else 0

theorem pairs_add (f g : Label → Label → ℝ) :
    pairs (fun i j => f i j + g i j) = pairs f + pairs g := by
  simp only [pairs, ← sum_add_distrib, ite_add_ite, add_zero]

theorem pairs_scale (r : ℝ) (f : Label → Label → ℝ) :
    pairs (fun i j => r * f i j) = r * pairs f := by
  simp only [pairs, mul_sum, mul_ite, mul_zero]

theorem pairs_sum {α : Type} [Fintype α] (f : α → Label → Label → ℝ) :
    pairs (fun i j => ∑ a, f a i j) = ∑ a, pairs (f a) :=
  calc
    _ = ∑ i, ∑ j, ∑ a, if i < j then f a i j else 0 :=
      sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
        if h : i < j then by simp [h] else by simp [h]
    _ = ∑ i, ∑ a, ∑ j, if i < j then f a i j else 0 := sum_congr rfl fun _ _ => sum_comm
    _ = _ := sum_comm

theorem pairs_le {f g : Label → Label → ℝ} (h : ∀ i j, i < j → f i j ≤ g i j) :
    pairs f ≤ pairs g :=
  sum_le_sum fun i _ => sum_le_sum fun j _ =>
    if hij : i < j then by simpa only [if_pos hij] using h i j hij
    else by simp [hij]

theorem pair_trace (f : Label → Label → ℝ) (hs : ∀ i j, f i j = f j i) :
    (∑ i, f i i) + pairs (fun i j => 2 * f i j) = ∑ i, ∑ j, f i j :=
  let g := fun i j => if i < j then f i j else 0
  let e (i j : Label) : (if i = j then f i j else 0) + (g i j + g j i) = f i j :=
    (lt_trichotomy i j).elim (fun h => by simp [g,h,h.not_gt,h.ne])
      (fun h => h.elim (fun hh => by simp [g,hh]) (fun h => by simp [g,h,h.not_gt,h.ne',hs j i]))
  let ec := sum_congr (s₁ := univ) rfl fun i _ => sum_congr (s₁ := univ) rfl fun j _ => e i j
  calc
    _ = (∑ i, f i i) + ((∑ i, ∑ j, g i j) + ∑ i, ∑ j, g j i) := by
      rw [pairs_scale, ← sum_comm (s := univ) (t := univ) (f := g), two_mul]
      rfl
    _ = _ := by simpa only [sum_add_distrib, sum_ite_eq, mem_univ, if_true] using ec

theorem projection_pairs {A : Matrix Label Label ℝ} (ha : A.PosSemidef)
    {X : Configuration} (hx : Admissible X) (n : ℕ) :
    0 ≤ (∑ i, A i i) + pairs (fun i j => 2 * (A i j * P n ⟪X i, X j⟫)) :=
  let f := fun i j => A i j * P n ⟪X i, X j⟫
  let hs (i j : Label) : f i j = f j i :=
    let e : A i j = A j i := by simpa using ha.isHermitian.apply j i
    by simp only [f, e, real_inner_comm (X j) (X i)]
  let hd (i : Label) : f i i = A i i := by simp [f, hx.2, P_one]
  let ht := (projection ha hx.2 n).trans_eq (pair_trace f hs).symm
  by simpa only [hd] using ht

theorem price_bound {α : Type} [Fintype α] (n : α → ℕ) (A : α → Matrix Label Label ℝ)
    (ha : ∀ a, (A a).PosSemidef) {X : Configuration} (hx : Admissible X)
    (r : ℝ) (hr : 0 ≤ r) (s : ℝ) (b : Label → Label → ℝ)
    (hp : ∀ i j, i < j → b i j + r * (∑ a, 2 * (A a i j * P (n a) ⟪X i, X j⟫)) ≤
      s * ‖X i - X j‖⁻¹) :
    pairs b - r * (∑ a, ∑ i, A a i i) ≤ s * energy X :=
  let f := fun a i j => 2 * (A a i j * P (n a) ⟪X i, X j⟫)
  let he : 0 ≤ r * ((∑ a, ∑ i, A a i i) + ∑ a, pairs (f a)) :=
    mul_nonneg hr (by
      simpa only [sum_add_distrib] using sum_nonneg (s := univ) (fun a _ => projection_pairs (ha a) hx (n a)))
  let hp' : pairs b + r * (∑ a, pairs (f a)) ≤ s * energy X :=
    calc
      _ = pairs (fun i j => b i j + r * (∑ a, f a i j)) := by
        rw [pairs_add, pairs_scale, pairs_sum f]
      _ ≤ pairs (fun i j => s * ‖X i-X j‖⁻¹) := pairs_le hp
      _ = _ := pairs_scale _ _
  by linarith only [hp', he]

