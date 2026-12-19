import T18.MarkedEstimate
import T18.MarkedNormal

/-! End of §3.2. The remaining hypotheses are the ordinary and marked
nonnegativity tests, paired with the cap and central band from §3.1. -/
namespace Thomson18.Marked
open scoped RealInnerProductSpace
open Finset
noncomputable section

open Queue CAP.ThreePoint

/-- These are the two residual sign tests. The values use the actual anchor
product, also at the two endpoints of a closed band. -/
structure Signs (Y : Configuration) (hy : Admissible Y) (a b : Label) : Prop where
  ordinary_nonneg : ∀ r, (endpoint r).common = (both Y a b).card →
    ∀ i j k, Distinct3 i j k → 0 ≤ ordinary r Y a b (phases Y hy a b) i j k
  marked_nonneg : ∀ p q, Adjacent (both Y a b).card p q →
    t₀ p ≤ ⟪Y a,Y b⟫ → ⟪Y a,Y b⟫ ≤ t₀ q → ∀ k ∈ rest a b,
    0 ≤ blend p q ⟪Y a,Y b⟫
      (special p Y (orient Y a b) a b (phases Y hy a b) k)
      (special q Y (orient Y a b) a b (phases Y hy a b) k)

def Cap (Y : Configuration) : Prop :=
  ∀ i j, i ≠ j → ⟪Y i,Y j⟫ ≤ 744/1000

def Central (Y : Configuration) : Prop :=
  ∀ i j, i ≠ j → (both Y i j).card = 0 →
    ⟪Y i,Y j⟫ < -8/100 ∨ 56/100 < ⟪Y i,Y j⟫

def SignTests : Prop :=
  ∀ Y : Configuration, ∀ hy : Admissible Y, Cap Y →
    ∀ a b : Label, a ≠ b → (both Y a b).card ≤ 1 →
    -(18:ℝ)/100 ≤ ⟪Y a,Y b⟫ → ⟪Y a,Y b⟫ ≤ (60:ℝ)/100 → Signs Y hy a b

theorem exclusion {Y : Configuration} (hy : Admissible Y) (hs : Gap.Stationary Y)
    (hu : energy Y ≤ U) {a b : Label} (h : a ≠ b) (tests : Signs Y hy a b) :
    ¬ Covered (both Y a b).card ⟪Y a,Y b⟫ :=
  let hn := orient_orth Y a b
  interpolated_exclusion hy hs hu h hn.1 hn.2 (phases Y hy a b)
    tests.ordinary_nonneg tests.marked_nonneg

theorem zero_gap (tests : SignTests) {Y : Configuration} (hy : Admissible Y)
    (hs : Gap.Stationary Y) (hu : energy Y ≤ U) (cap : Cap Y) (central : Central Y)
    (a b : Label) (h : a ≠ b) (hc : (both Y a b).card = 0) :
    ⟪Y a,Y b⟫ < -18/100 ∨ 60/100 < ⟪Y a,Y b⟫ :=
  or_iff_not_imp_left.mpr fun hl => lt_of_not_ge fun hr =>
    let hoe := tests Y hy cap a b h (hc.trans_le (by decide)) (le_of_not_gt hl) hr
    exclusion hy hs hu h hoe (hc.symm ▸ band_zero (le_of_not_gt hl) hr (central a b h hc))

theorem one_gap (tests : SignTests) {Y : Configuration} (hy : Admissible Y)
    (hs : Gap.Stationary Y) (hu : energy Y ≤ U) (cap : Cap Y)
    (a b : Label) (h : a ≠ b) (hc : (both Y a b).card = 1) :
    ⟪Y a,Y b⟫ < 25/100 ∨ 45/100 < ⟪Y a,Y b⟫ :=
  or_iff_not_imp_left.mpr fun hl => lt_of_not_ge fun hr =>
    let hoe := tests Y hy cap a b h hc.le (by linarith only [le_of_not_gt hl]) (by linarith only [hr])
    exclusion hy hs hu h hoe (hc.symm ▸ band_one (le_of_not_gt hl) hr)

/-- The exact interface for the graph bounds. -/
theorem geometric (tests : SignTests) {Y : Configuration} (hy : Admissible Y)
    (hs : Gap.Stationary Y) (hu : energy Y ≤ U) (cap : Cap Y) (central : Central Y)
    (high : ∀ i j, i ≠ j → ¬ Contact Y i j → 35/100 ≤ ⟪Y i,Y j⟫ → 2 ≤ (thinBoth Y i j).card) :
    Geometric Y :=
  ⟨cap,zero_gap tests hy hs hu cap central,one_gap tests hy hs hu cap,high⟩
end
end Thomson18.Marked

