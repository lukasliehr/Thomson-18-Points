import T18.GapVelocity
import T18.Generators

/-! Full stationarity from a restricted minimum (§9.2).
The simultaneous two-height variation moves each representative along its own
tangent force. Equivariance propagates this to the complete configuration.
The derivative is therefore a sum of eighteen squared norms. -/
noncomputable section
namespace Thomson18.Gap
open scoped RealInnerProductSpace
open Finset

open Generators

private theorem fixed_second (p : ℝ × ℝ) (i : Label) (hi : f i = i) :
    direction p i 1 = 0 :=
  let he : F (direction p i) = direction p i :=
    (rowForce_equivariant (F_rings p.1 p.2) i).trans (congrArg (direction p) hi)
  let h : -(direction p i 1) = direction p i 1 := congrArg (fun x : Point => x 1) he
  by linarith only [h]

private theorem north_force {p : ℝ × ℝ} (ha : Admissible (rings p.1 p.2)) :
    direction p 0 = 0 :=
  let x := direction p 0
  let hf : S x = direction p 1 := rowForce_equivariant (S_rings p.1 p.2) 0
  let hy : x 1 = 0 := fixed_second p 0 rfl
  let hs : (x 0 + x 1) / Real.sqrt 2 = 0 :=
    (congrArg (fun z : Point => z 1) hf).trans (fixed_second p 1 rfl)
  let hx : x 0 = 0 := by simpa only [hy, add_zero] using
    (div_eq_zero_iff.mp hs).resolve_right (show Real.sqrt 2 ≠ 0 by positivity)
  let ht : ⟪(!₂[0,0,1] : Point), x⟫ = 0 := rowForce_tangent ha 0
  let hz : x 2 = 0 := by simpa [PiLp.inner_apply, Fin.sum_univ_three] using ht
  PiLp.ext fun k => by fin_cases k <;> [exact hx; exact hy; exact hz]

private theorem all_orbits (P : Label → Prop) (step : ∀ i, P i → P (s i))
    (h0 : P 0) (h2 : P 2) (h10 : P 10) : ∀ i, P i :=
  let h1 : P 1 := step 0 h0
  let h14 : P 14 := step 2 h2
  let h3 : P 3 := step 14 h14
  let h15 : P 15 := step 3 h3
  let h4 : P 4 := step 15 h15
  let h16 : P 16 := step 4 h4
  let h5 : P 5 := step 16 h16
  let h17 : P 17 := step 5 h5
  let h6 : P 6 := step 10 h10
  let h11 : P 11 := step 6 h6
  let h7 : P 7 := step 11 h11
  let h12 : P 12 := step 7 h7
  let h8 : P 8 := step 12 h12
  let h13 : P 13 := step 8 h8
  let h9 : P 9 := step 13 h13
  fun i => by fin_cases i <;>
    [exact h0; exact h1; exact h2; exact h3; exact h4; exact h5; exact h6;
     exact h7; exact h8; exact h9; exact h10; exact h11; exact h12; exact h13;
     exact h14; exact h15; exact h16; exact h17]

/-- Full spherical stationarity follows from the two-height minimum. -/
theorem stationary_rings {p : ℝ × ℝ} (hp : Height.K p) (ha : Admissible (rings p.1 p.2))
    (hm : ∀ q, Height.J q → p ≠ q → Height.f p < Height.f q) :
    Stationary (rings p.1 p.2) :=
  stationary_of_velocities hp ha hm <|
    all_orbits (Velocity p) (velocity_map S_rings p)
      (velocity_pole (north_force ha))
      (velocity_A hp ha (fixed_second p 2 rfl))
      (velocity_B hp ha (fixed_second p 10 rfl))

end Thomson18.Gap

