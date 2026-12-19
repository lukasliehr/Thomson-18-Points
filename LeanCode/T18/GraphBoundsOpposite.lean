import T18.GraphBoundsCone
import T18.GraphBoundsChord

/-! Two triangles erected on the same base must lie on opposite sides of
its plane. A positive coefficient of one apex in the expansion of the
other gives either a contained vertex or a forbidden mixed crossing.
The coefficient zero is excluded by the same argument. -/
noncomputable section
namespace Thomson18.Crossing
open scoped RealInnerProductSpace
open Finset


structure Scene (Y : Configuration) : Prop where
  admissible : Admissible Y
  cap : ∀ i j, i ≠ j → ⟪Y i,Y j⟫ ≤ 0.744
  avoid : Noncrossing Y

structure Apex (Y : Configuration) (i j p : Label) : Prop where
  left_ne : i ≠ p
  right_ne : j ≠ p
  left : 0.35 ≤ ⟪Y i,Y p⟫
  right : 0.37 ≤ ⟪Y j,Y p⟫

variable {Y : Configuration} {i j p q r : Label}

theorem Apex.left_rev (h : Apex Y i j p) : 0.35 ≤ ⟪Y p,Y i⟫ := by
  rw [real_inner_comm]; exact h.left

theorem Apex.right_rev (h : Apex Y i j p) : 0.37 ≤ ⟪Y p,Y j⟫ := by
  rw [real_inner_comm]; exact h.right

private theorem exterior (hs : Scene Y) (hij : 0.37 ≤ ⟪Y i,Y j⟫)
    (hp : Apex Y i j p) (hq : Apex Y i j q) (hne : p ≠ q)
    {d a b c : ℝ} (hd : 0 ≤ d) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hn : 0 < d ∨ 0 < a+b+c) :
    d • Y p ≠ a • Y q + b • Y i + c • Y j :=
  no_cone (hs.admissible.2 p) (hs.admissible.2 q) (hs.admissible.2 i) (hs.admissible.2 j)
    hd ha hb hc hn (hs.cap _ _ hne) (hs.cap _ _ hp.left_ne.symm)
    (hs.cap _ _ hp.right_ne.symm) hq.left_rev
    (by linarith only [hq.right_rev]) (by linarith only [hij])

theorem opposite (hs : Scene Y) (he : i ≠ j) (hij : 0.37 ≤ ⟪Y i,Y j⟫)
    (hp : Apex Y i j p) (hq : Apex Y i j q) (hne : p ≠ q)
    {a b c : ℝ} (ha : 0 ≤ a) :
    Y p ≠ a • Y q + b • Y i + c • Y j :=
  fun eq =>
    if h₁ : b ≤ 0 then
      if h₂ : c ≤ 0 then
        exterior hs hij hq hp hne.symm ha zero_le_one (neg_nonneg.mpr h₁) (neg_nonneg.mpr h₂)
          (.inr (by linarith only [h₁,h₂]))
          (by rw [eq,one_smul,neg_smul,neg_smul]; abel)
      else
        have h₂' := lt_of_not_ge h₂
        uncross hs.avoid hp.left_ne.symm hq.right_ne.symm hne hp.right_ne.symm
          hq.left_ne he hp.left_rev hq.right_rev zero_le_one (neg_nonneg.mpr h₁) ha h₂'.le
          (by linarith only [h₁]) (add_pos_of_nonneg_of_pos ha h₂')
          (by rw [one_smul,eq,neg_smul]; abel)
    else
      have h₁' := lt_of_not_ge h₁
      if h₂ : c ≤ 0 then
        uncross hs.avoid hq.left_ne.symm hp.right_ne.symm hne.symm hq.right_ne.symm
          hp.left_ne he hq.left_rev hp.right_rev ha h₁'.le zero_le_one (neg_nonneg.mpr h₂)
          (add_pos_of_nonneg_of_pos ha h₁') (by linarith only [h₂])
          (by rw [one_smul,eq,neg_smul]; abel)
      else
        exterior hs hij hp hq hne zero_le_one ha h₁'.le (lt_of_not_ge h₂).le
          (.inl zero_lt_one) (by rw [one_smul,eq])

end Thomson18.Crossing

