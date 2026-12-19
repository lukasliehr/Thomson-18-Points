import T18.AnchorsLower

/-! # Choosing the frame of a non-antipodal marked pair -/
noncomputable section
namespace Thomson18.Anchors
open Zonal
open scoped RealInnerProductSpace

def cross (x y : Point) : Point :=
  !₂[x 1 * y 2 - x 2 * y 1, x 2 * y 0 - x 0 * y 2, x 0 * y 1 - x 1 * y 0]

theorem cross_rule (a b x y : Point) :
    ⟪cross a b,x⟫ * ⟪cross a b,y⟫ =
      (⟪a,a⟫ * ⟪b,b⟫ - ⟪a,b⟫^2) * ⟪x,y⟫ -
      ⟪a,a⟫ * ⟪b,x⟫ * ⟪b,y⟫ - ⟪b,b⟫ * ⟪a,x⟫ * ⟪a,y⟫ +
      ⟪a,b⟫ * (⟪a,x⟫ * ⟪b,y⟫ + ⟪a,y⟫ * ⟪b,x⟫) :=
  have x₀ : cross a b 0 = a 1*b 2 - a 2*b 1 := rfl
  have x₁ : cross a b 1 = a 2*b 0 - a 0*b 2 := rfl
  have x₂ : cross a b 2 = a 0*b 1 - a 1*b 0 := rfl
  by
    simp only [point_dot, x₀, x₁, x₂]
    ring

def basisImage (a b x : Point) : Point := !₂[⟪b,x⟫, ⟪cross a b,x⟫, ⟪a,x⟫]

theorem basis_dot (a b : Point) (ha : ⟪a,a⟫ = 1) (hb : ⟪b,b⟫ = 1)
    (hab : ⟪a,b⟫ = 0) (x y : Point) :
    ⟪x,y⟫ = ⟪basisImage a b x, basisImage a b y⟫ :=
  calc
    _ = ⟪b,y⟫ * ⟪b,x⟫ + (⟪cross a b,y⟫ * ⟪cross a b,x⟫ + ⟪a,y⟫ * ⟪a,x⟫) := by
      rw [cross_rule, ha, hb, hab, real_inner_comm x y]
      ring
    _ = _ := (point_dot (basisImage a b x) (basisImage a b y)).symm

def bisector (x y : Point) := (2 * Real.sqrt ((1 + ⟪x,y⟫) / 2))⁻¹ • (x+y)
def axisDiff (x y : Point) := (2 * Real.sqrt ((1 - ⟪x,y⟫) / 2))⁻¹ • (x-y)
def frame (X : Configuration) (i j : Label) : Configuration :=
  fun k => basisImage (bisector (X i) (X j)) (axisDiff (X i) (X j)) (X k)

theorem unit_scale {u : Point} {p : ℝ} (hu : ⟪u,u⟫ = 4*p) (hp : 0 < p) :
    ⟪(2*Real.sqrt p)⁻¹ • u,(2*Real.sqrt p)⁻¹ • u⟫ = 1 :=
  have ht : (2 * Real.sqrt p)^2 = 4*p := by
    rw [mul_pow, Real.sq_sqrt hp.le]
    ring
  by
    rw [real_inner_smul_left,real_inner_smul_right,hu,← ht]
    field_simp

variable {X : Configuration} {i j : Label}

theorem frame_isometry (ha : Admissible X) (hlo : -1 < ⟪X i,X j⟫) (hhi : ⟪X i,X j⟫ < 1)
    (k l : Label) : ⟪X k,X l⟫ = ⟪frame X i j k, frame X i j l⟫ :=
  have h1 : ⟪X i,X i⟫ = 1 := by simp [ha.2]
  have h2 : ⟪X j,X j⟫ = 1 := by simp [ha.2]
  have h3 : ⟪X j,X i⟫ = ⟪X i,X j⟫ := real_inner_comm _ _
  have e1 : ⟪X i+X j,X i+X j⟫ = 4*((1+⟪X i,X j⟫)/2) := by
    simp only [inner_add_left, inner_add_right,h1,h2,h3]
    ring
  have e2 : ⟪X i-X j,X i-X j⟫ = 4*((1-⟪X i,X j⟫)/2) := by
    simp only [inner_sub_left, inner_sub_right,h1,h2,h3]
    ring
  have e3 : ⟪bisector (X i) (X j), axisDiff (X i) (X j)⟫ = 0 := by
    simp only [bisector,axisDiff,real_inner_smul_left,real_inner_smul_right,inner_sub_right,
      inner_add_left,h1,h2,h3]
    ring
  basis_dot _ _ (unit_scale e1 (by linarith)) (unit_scale e2 (by linarith)) e3 (X k) (X l)

theorem frame_unit (ha : Admissible X) (hlo : -1 < ⟪X i,X j⟫) (hhi : ⟪X i,X j⟫ < 1)
    (k : Label) : ‖frame X i j k‖ = 1 :=
  have he := frame_isometry ha hlo hhi k k
  by
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ha.2] at he
    nlinarith [norm_nonneg (frame X i j k)]

end Thomson18.Anchors

