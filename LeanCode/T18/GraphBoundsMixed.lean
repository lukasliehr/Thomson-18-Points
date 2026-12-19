import T18.GraphBoundsCrossingBounds
import T18.Penalty
import T18.GraphBoundsDefs

/-! Mixed crossings require only the marked stationary test of C04. -/
noncomputable section
namespace Thomson18.Crossing
open scoped RealInnerProductSpace

def MixedTest (Y : Configuration) : Prop :=
  ∀ i j k l, i ≠ j → k ≠ l → i ≠ k → i ≠ l → j ≠ k → j ≠ l →
    Constraints ⟪Y i,Y j⟫ ⟪Y k,Y l⟫ ⟪Y i,Y k⟫ ⟪Y i,Y l⟫ ⟪Y j,Y k⟫ ⟪Y j,Y l⟫ →
    0.72 ≤ ⟪Y i,Y j⟫ + ⟪Y k,Y l⟫ → 120.084736798 < energy Y

def Noncrossing (Y : Configuration) : Prop :=
  ∀ i j k l, i ≠ j → k ≠ l → i ≠ k → i ≠ l → j ≠ k → j ≠ l →
    0.35 ≤ ⟪Y i,Y j⟫ → 0.37 ≤ ⟪Y k,Y l⟫ →
    ∀ a b : ℝ, |a| ≤ 1 → |b| ≤ 1 → ¬ crossAt (Y i) (Y j) (Y k) (Y l) a b

theorem noncrossing {Y : Configuration} (ha : Admissible Y)
    (hc : ∀ i j, i ≠ j → ⟪Y i,Y j⟫ ≤ 744/1000) (ht : MixedTest Y) (hu : energy Y ≤ U) :
    Noncrossing Y :=
  fun i j k l hij hkl hik hil hjk hjl hv hw a b ha' hb' hx =>
    have cap : ∀ i j, i ≠ j → ⟪Y i,Y j⟫ ≤ 0.744 :=
      fun i j h => (hc i j h).trans (by norm_num)
    have h₁ : ⟪Y i,Y j⟫ ∈ Set.Icc (0.35:ℝ) 1 :=
      ⟨hv,(cap i j hij).trans (by norm_num)⟩
    have h₂ : ⟪Y k,Y l⟫ ∈ Set.Icc (0.35:ℝ) 1 :=
      ⟨(show (0.35:ℝ) ≤ 0.37 by norm_num).trans hw,(cap k l hkl).trans (by norm_num)⟩
    have hgeo := geometry hx (ha.2 i) (ha.2 j) (ha.2 k) (ha.2 l) ha' hb' h₁ h₂
      (cap i k hik) (cap i l hil) (cap j k hjk) (cap j l hjl)
    have hgt := ht i j k l hij hkl hik hil hjk hjl hgeo (by linarith only [hv,hw])
    (hu.trans (show U ≤ 120.084736798 by norm_num [U])).not_gt hgt

end Thomson18.Crossing
