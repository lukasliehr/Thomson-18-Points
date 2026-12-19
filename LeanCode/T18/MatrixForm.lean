import T18.GapDefs

/-! # Matrix of the quadratic form in equation (9), natural ring order -/
namespace Thomson18.LocalMatrix
open scoped RealInnerProductSpace
noncomputable section

def beta (X : Configuration) (i j : Label) : ℝ := Gap.b ⟪X i,X j⟫ ‖X i-X j‖
def half (X : Configuration) (i j : Label) : ℝ := (2 * ‖X i-X j‖ ^ 3)⁻¹
def rotation (X : Configuration) (i : Label) (k : Fin 3) (j : Label) (l : Fin 3) : ℝ :=
  (if k = l then ⟪X i,X j⟫ else 0) - X i l * X j k
def radialPair (X : Configuration) (i : Label) (k l : Fin 3) (t : Label) : ℝ :=
  if i = t then 0 else beta X i t * X t k * X t l -
    (if k = l then ⟪X i,X t⟫ * half X i t else 0)
def interaction (X : Configuration) (i : Label) (k : Fin 3) (j : Label) (l : Fin 3) : ℝ :=
  if i = j then 480 * X i k * X i l + ∑ t, radialPair X i k l t
  else beta X i j * X j k * X i l + (if k = l then half X i j else 0)
def entry (X : Configuration) (i : Label) (k : Fin 3) (j : Label) (l : Fin 3) : ℝ :=
  rotation X i k j l + interaction X i k j l
def unstack : Fin 54 ≃ Label × Fin 3 := (@finProdFinEquiv 18 3).symm
def H (X : Configuration) : Matrix (Fin 54) (Fin 54) ℝ :=
  fun r c => entry X (unstack r).1 (unstack r).2 (unstack c).1 (unstack c).2

end
end Thomson18.LocalMatrix

