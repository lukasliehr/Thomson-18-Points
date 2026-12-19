import T18.Basic

/-!
# Local comparison quantities for eighteen points
Natural ring order throughout. We restrict the coercivity inequality to
displacements with zero infinitesimal rotation, where the last term of (9)
vanishes. This is precisely the subspace used in the local proof.
-/
noncomputable section
namespace Thomson18.Gap
open scoped RealInnerProductSpace

def h (s : ℝ) : ℝ :=
  1/80 * Real.sqrt (2*(1-s^2)) + (1+|s|) * (1/80)^2 / 2

def V (s u : ℝ) : ℝ := Real.sqrt (u^2 + 2*h s)

def c (u v : ℝ) : ℝ := 2*(2*u+v)/(u^3*v*(u+v)^2)

def b (s u : ℝ) : ℝ := 240 * c u (V s u) / (240 + c u (V s u))

def Frame (X : Configuration) : Prop :=
  ∀ z : Point, 595/100 * ‖z‖^2 ≤ ∑ i, ⟪X i, z⟫^2

def Stationary (X : Configuration) : Prop :=
  ∀ i, ∑ j, (‖X i - X j‖⁻¹)^3 • (X j - ⟪X i, X j⟫ • X i) = (0 : Point)

def Gauge (X d : Configuration) : Prop :=
  ∀ k l : Fin 3, ∑ i, d i k * X i l = ∑ i, d i l * X i k

def Coercive (X : Configuration) : Prop :=
  ∀ d : Configuration, Gauge X d →
    (∑ i, ‖d i‖^2)/50 ≤
      (∑ i, ∑ j, if i < j then
        (⟪d i, d j⟫ - ⟪X i, X j⟫/2 * (‖d i‖^2 + ‖d j‖^2)) / ‖X i - X j‖^3 +
          b ⟪X i, X j⟫ ‖X i - X j‖ * (⟪X i, d j⟫ + ⟪X j, d i⟫)^2
        else 0) + 480 * (∑ i, ⟪X i, d i⟫^2)

end Thomson18.Gap

