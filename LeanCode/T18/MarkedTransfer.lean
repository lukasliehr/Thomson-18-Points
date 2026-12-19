import T18.MarkedSum

/-! Move the cross terms with an extra row to the marked triples. -/
namespace Thomson18.Marked
open scoped RealInnerProductSpace
open Finset
noncomputable section

open CAP.ThreePoint Labelled

/-- Sum involving a root's self row, counted in both directions. -/
def incidence (s : Triple) (i j : Label) := s i i j + s i j i

def collapse (s : Triple) (i j k : Label) :=
  s i j k - (if i = j then s i i k else 0) - (if i = k then s i j i else 0) +
  (if i = j then (if i = k then ∑ t, incidence s i t else 0) else 0)

theorem collapse_sum (s : Triple) (i : Label) :
    ∑ j, ∑ k, collapse s i j k = ∑ j, ∑ k, s i j k := by
  simp only [collapse, incidence, sum_add_distrib, sum_sub_distrib,
    sum_ite_irrel, sum_ite_eq, sum_const_zero, mem_univ, if_true]
  ring

theorem collapse_symm {s : Triple} (hs : ∀ i j k, s i j k = s i k j)
    (i j k : Label) : collapse s i j k = collapse s i k j :=
  let h : (if i = j then (if i = k then ∑ t, incidence s i t else 0) else 0) =
      (if i = k then (if i = j then ∑ t, incidence s i t else 0) else 0) := by
    split_ifs <;> rfl
  by
    rw [collapse, collapse, hs i j k, hs i i j, hs i i k, h]
    ring

theorem collapse_diag (s : Triple) (i : Label) :
    collapse s i i i = (∑ t, incidence s i t) - s i i i := by
  simp only [collapse, ite_true, eq_self]
  ring

theorem split_rest {a b : Label} (h : a ≠ b) (f : Label → ℝ) :
    ∑ j, f j = (∑ j ∈ rest a b, f j) + f b + f a :=
  let hb : b ∈ (univ : Finset Label).erase a := mem_erase.mpr ⟨h.symm, mem_univ _⟩
  (sum_erase_add _ f (mem_univ a)).symm.trans
    (congrArg (· + f a) (sum_erase_add _ f hb).symm)

def augmentation (s : Triple) (a b k : Label) :=
  -(incidence s a k + incidence s b k) -
    (incidence s a b + incidence s b a + s a a a + s b b b)/16

theorem augmentation_sum {a b : Label} (h : a ≠ b) {s : Triple}
    (hs : ∀ i j k, s i j k = s i k j) (ho : ∀ i, i ≠ a → i ≠ b → ∀ j, s i i j = 0) :
    ∑ t ∈ rest a b, augmentation s a b t = -(∑ i, collapse s i i i) :=
  let hz : ∑ i ∈ rest a b, collapse s i i i = 0 :=
    sum_eq_zero fun i hi =>
      let hr := mem_rest.mp hi
      let h₀ := ho i hr.1.symm hr.2.symm
      let h₁ : ∀ j, s i j i = 0 := fun j => (hs i j i).trans (h₀ j)
      by simp only [collapse_diag, incidence, h₀, h₁, add_zero, sum_const_zero, sub_zero]
  let haa : incidence s a a = s a a a + s a a a := rfl
  let hbb : incidence s b b = s b b b + s b b b := rfl
  by
    simp only [augmentation, sum_sub_distrib, sum_neg_distrib, sum_add_distrib, rest_const h]
    rw [split_rest h (fun i => collapse s i i i), hz, collapse_diag, collapse_diag,
      split_rest h (incidence s a), split_rest h (incidence s b), haa, hbb]
    ring

def share (Y : Configuration) (s : Triple) (z : Pair) (i j _ : Label) :=
  (‖Y i - Y j‖⁻¹ - 2*z i j - diagonal s i j)/16

theorem share_alloc (Y : Configuration) (s : Triple) (z : Pair)
    (i j : Label) (h : i ≠ j) :
    allocated s (share Y s z) i j + 2*z i j ≤ ‖Y i - Y j‖⁻¹ :=
  let hf : (univ.filter fun k => i ≠ k ∧ j ≠ k) = rest i j :=
    Finset.ext fun k => by simp only [mem_rest,mem_filter,mem_univ,true_and]
  let he : (∑ k ∈ rest i j, share Y s z i j k) = ‖Y i - Y j‖⁻¹ - 2*z i j - diagonal s i j :=
    rest_const h _
  by
    rw [allocated, ← sum_filter, hf, he]
    linarith

theorem share_symm (Y : Configuration) (s : Triple) {z : Pair}
    (hz : ∀ i j, z i j = z j i) (i j k : Label) :
    share Y s z i j k = share Y s z j i k := by
  rw [share, share, hz i j, norm_sub_rev (Y i) (Y j), diagonal, diagonal]
  ring

def slack (r : Fin 19) (Y : Configuration) (s : Triple) (z : Pair) (i j k : Label) :=
  tri s (share Y s z) i j k - (b₀ r + τ r + trace z / 816)

theorem swap12 (r : Fin 19) (Y : Configuration) {s : Triple} {z : Pair}
    (hs : ∀ i j k, s i j k = s i k j) (hz : ∀ i j, z i j = z j i) (i j k : Label) :
    slack r Y s z i j k = slack r Y s z j i k := by
  rw [slack,slack,tri,tri,share_symm Y s hz i j k,hs k i j]
  ring

theorem swap23 (r : Fin 19) (Y : Configuration) {s : Triple} {z : Pair}
    (hs : ∀ i j k, s i j k = s i k j) (hz : ∀ i j, z i j = z j i) (i j k : Label) :
    slack r Y s z i j k = slack r Y s z i k j := by
  rw [slack,slack,tri,tri,share_symm Y s hz j k i,hs i j k]
  ring

private theorem count_hits {g : Triple} (h12 : ∀ i j k, g i j k = g j i k)
    (h23 : ∀ i j k, g i j k = g i k j)
    (a b i j k : Label) (h : Distinct3 i j k) (h0 : 0 ≤ g i j k) :
    hits a b (g a b) i j k ≤ g i j k :=
  let h1 := h12 i j k
  let h2 := h23 i j k
  let h3 := h23 j i k
  let h4 := h12 i k j
  let h5 := h12 j k i
  by grind only [hits,pick,Distinct3]

theorem hit_bound (r : Fin 19) (Y : Configuration) {s : Triple} {z : Pair}
    (hs : ∀ i j k, s i j k = s i k j) (hz : ∀ i j, z i j = z j i) (a b : Label)
    (hn : ∀ i j k, Distinct3 i j k → 0 ≤ slack r Y s z i j k)
    (i j k : Label) (h : Distinct3 i j k) :
    b₀ r + τ r + trace z/816 + hits a b (slack r Y s z a b) i j k ≤
      tri s (share Y s z) i j k :=
  let he := count_hits (swap12 r Y hs hz) (swap23 r Y hs hz) a b i j k h (hn i j k h)
  (add_comm _ _).trans_le (le_sub_iff_add_le.mp he)
end
end Thomson18.Marked

