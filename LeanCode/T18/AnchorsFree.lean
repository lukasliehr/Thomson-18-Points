import T18.AnchorsCap
import T18.AnchorsFreeRecords

/-! # Closed central bands for a pair with no common neighbor -/
noncomputable section
namespace Thomson18.Anchors
open scoped RealInnerProductSpace Classical
open Finset

def FreeBand (a b : ℝ) : Prop :=
  ∀ X : Configuration, Admissible X → Gap.Stationary X → energy X ≤ 120.08446745 →
    Marked.Cap X → ∀ i j, i ≠ j → (Queue.both X i j).card = 0 →
      a ≤ ⟪X i,X j⟫ → ⟪X i,X j⟫ ≤ b → False

theorem band_join {a b c : ℝ} (lo : FreeBand a b) (hi : FreeBand b c) : FreeBand a c :=
  fun X hy hs he hc i j hij hn h₁ h₂ =>
    (le_total ⟪X i,X j⟫ b).elim (lo X hy hs he hc i j hij hn h₁)
      (fun h => hi X hy hs he hc i j hij hn h h₂)

end Thomson18.Anchors
