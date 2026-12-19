import Mathlib

noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace Thomson18

abbrev Point := EuclideanSpace ℝ (Fin 3)
abbrev Label := Fin 18
abbrev Configuration := Label → Point

def Admissible (x : Configuration) : Prop :=
  Function.Injective x ∧ ∀ i, ‖x i‖ = 1

def energy (x : Configuration) : ℝ :=
  ∑ i : Label, ∑ j : Label, if i < j then ‖x i - x j‖⁻¹ else 0

def rings (a b : ℝ) : Configuration :=
  let u := Real.sqrt (1 - a^2)
  let v := Real.sqrt ((1 - b^2) / 2)
  let w := Real.sqrt (1 - b^2)
  let z := Real.sqrt ((1 - a^2) / 2)
  ![!₂[0, 0, 1], !₂[0, 0, -1],
    !₂[u, 0, a], !₂[0, u, a], !₂[-u, 0, a], !₂[0, -u, a],
    !₂[v, v, b], !₂[-v, v, b], !₂[-v, -v, b], !₂[v, -v, b],
    !₂[w, 0, -b], !₂[0, w, -b], !₂[-w, 0, -b], !₂[0, -w, -b],
    !₂[z, z, -a], !₂[-z, z, -a], !₂[-z, -z, -a], !₂[z, -z, -a]]

def Congruent (x y : Configuration) : Prop :=
  ∃ (σ : Equiv.Perm Label) (Q : Point ≃ₗᵢ[ℝ] Point), ∀ i, y i = Q (x (σ i))

def Symmetries (x : Configuration) : Set (Point ≃ₗᵢ[ℝ] Point) :=
  {Q | Set.image Q (Set.range x) = Set.range x}

def supportSets (x : Configuration) (n : ℕ) : Set (Finset Label) :=
  {s | s.card = n ∧ ∃ (v : Point) (b : ℝ), v ≠ 0 ∧
    ∀ i, ⟪v, x i⟫ ≤ b ∧ (i ∈ s ↔ ⟪v, x i⟫ = b)}

def StrictDigits (x : ℝ) (k n : ℕ) : Prop :=
  (k : ℝ) < x * 10^n ∧ x * 10^n < (k : ℝ) + 1

end Thomson18
