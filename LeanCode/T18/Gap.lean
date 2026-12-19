import T18.GapFrame
import T18.GapSum
import T18.Minimizer

/-! The aligned quadratic gap, Sections 10.1 through 10.3.
The hypothesis uses the full Gram sum, twice the sum on unordered pairs.
No choice of orientation for the alignment is imposed. -/
noncomputable section
namespace Thomson18.Gap
open scoped RealInnerProductSpace
open Finset

/-- Align an admissible competitor and control its squared distance by the energy gap. -/
theorem local_gap {X Y : Configuration} (hx : Admissible X) (hy : Admissible Y)
    (hf : Frame X) (hs : Stationary X) (hH : Coercive X)
    (hδ : (∑ i, ∑ j, (⟪Y i, Y j⟫ - ⟪X i, X j⟫)^2) < 2*(3/100:ℝ)^2) :
    ∃ Q : Point ≃ₗᵢ[ℝ] Point, (∑ i, ‖Q (Y i) - X i‖^2)/800 ≤ energy Y - energy X :=
  let ⟨Q, hg, hr⟩ := alignment hf hδ
  let d := Q ∘ Y - X
  let he : X + d = Q ∘ Y := add_sub_cancel _ _
  let hc : Congruent Y (X + d) := ⟨Equiv.refl Label, Q, fun i => congrFun he i⟩
  let hz := admissible_congruent hc hy
  ⟨Q, (aligned_gap hx hz hs hH hg hr).trans_eq
    (congrArg (· - energy X) (energy_congruent hc))⟩

end Thomson18.Gap

