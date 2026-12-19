import T18.QueueSound

/-! Strong product boxes of Section 5.4 and adjacency of the contact drawing. -/
noncomputable section
namespace Thomson18.Queue

open scoped RealInnerProductSpace Classical
open Finset

def Fits (box : Nat) (Y : Configuration) : Prop :=
  ∀ i j : Label, i < j →
    ((ends box i j).1 : ℝ) ≤ (⟪Y i,Y j⟫ + 1) * 10^9 ∧
    (⟪Y i,Y j⟫ + 1) * 10^9 ≤ ((ends box i j).2 : ℝ)

def Contact (Y : Configuration) (i j : Label) : Prop :=
  i ≠ j ∧ 37/100 ≤ ⟪Y i,Y j⟫

def Realizes (Y : Configuration) (g : Nat) : Prop :=
  ∀ i j, edge g i j = true ↔ Contact Y i j

def both (Y : Configuration) (i j : Label) : Finset Label :=
  univ.filter fun k => Contact Y i k ∧ Contact Y j k

def thin (Y : Configuration) (i j : Label) : Prop :=
  Contact Y i j ∧ (both Y i j).card ≤ 1

def thinBoth (Y : Configuration) (i j : Label) : Finset Label :=
  univ.filter fun k => thin Y i k ∧ thin Y j k

/-- The pair cap, the two excluded marked bands and the high nonedge
consequence of the drawing argument. All bounds refer to the original
configuration, without reference to a stored interval or labelling. -/
structure Geometric (Y : Configuration) : Prop where
  cap : ∀ i j, i ≠ j → ⟪Y i,Y j⟫ ≤ 744/1000
  zero : ∀ i j, i ≠ j → (both Y i j).card = 0 →
    ⟪Y i,Y j⟫ < -18/100 ∨ 60/100 < ⟪Y i,Y j⟫
  one : ∀ i j, i ≠ j → (both Y i j).card = 1 →
    ⟪Y i,Y j⟫ < 25/100 ∨ 45/100 < ⟪Y i,Y j⟫
  high : ∀ i j, i ≠ j → ¬ Contact Y i j → 35/100 ≤ ⟪Y i,Y j⟫ →
    2 ≤ (thinBoth Y i j).card

end Thomson18.Queue
