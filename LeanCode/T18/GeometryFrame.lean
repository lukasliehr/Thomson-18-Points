import T18.GeometryHull
import T18.Generators

/-!
# Symmetry group of the two-height configuration

The ordered frame with labels 0, 2, 3 has a strictly positive determinant.
Its first vertex lies in the unique antipodal pair. The three pairs in
the frame are edges. A finite check matches every image of this frame
to exactly one generated symmetry.
-/

noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace Thomson18.Geometry
open Thomson18.Generators

abbrev Orth := Point ≃ₗᵢ[ℝ] Point
abbrev Code := Fin 8 × Bool

def spinPow : ℕ → Orth
  | 0 => LinearIsometryEquiv.refl ℝ Point
  | n+1 => (spinPow n).trans S

def permPow : ℕ → Equiv.Perm Label
  | 0 => Equiv.refl Label
  | n+1 => (permPow n).trans s

def motion (u : Code) : Orth :=
  if u.2 then F.trans (spinPow u.1) else spinPow u.1

def action (u : Code) : Equiv.Perm Label :=
  if u.2 then f.trans (permPow u.1) else permPow u.1

def frame (u : Code) : Triple := (action u 0, action u 2, action u 3)

theorem spinPow_apply (a b : ℝ) (i : Label) :
    ∀ n : ℕ, spinPow n (rings a b i) = rings a b (permPow n i)
  | 0 => rfl
  | n+1 => (congrArg S (spinPow_apply a b i n)).trans (S_rings _ _ _)

theorem motion_apply (a b : ℝ) (u : Code) (i : Label) :
    motion u (rings a b i) = rings a b (action u i) :=
  if h : u.2 then by
    simpa only [motion,action,h,↓reduceIte,LinearIsometryEquiv.trans_apply,Equiv.trans_apply,F_rings]
      using spinPow_apply a b (f i) u.1
  else by
    simpa [motion,action,h] using spinPow_apply a b i u.1

set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

theorem frame_unique : ∀ u v : Code, frame u = frame v → u = v := by decide +kernel

theorem pole_only : ∀ i j : Label, approx i j < -999990000000 → i = 0 ∨ i = 1 :=
  by decide +kernel

def allFrames : Bool := allLabels fun i =>
  if i = 0 ∨ i = 1 then allLabels fun j =>
    if edge i j then allLabels fun k =>
      if edge i k && edge j k then decide (∃ u : Code, frame u = (i,j,k)) else true
    else true
  else true

theorem frames_ok : allFrames = true := by decide +kernel

theorem frame_match {i j k : Label} (hi : i = 0 ∨ i = 1)
    (hij : edge i j = true) (hik : edge i k = true) (hjk : edge j k = true) :
    ∃ u : Code, frame u = (i,j,k) := by
  have h₁ := allLabels_of frames_ok i
  rw [if_pos hi] at h₁
  have h₂ := allLabels_of h₁ j
  rw [if_pos hij] at h₂
  simpa [hik,hjk] using allLabels_of h₂ k

theorem frame_det : 18000000000000 < detI 0 2 3 := by decide +kernel

end Thomson18.Geometry

