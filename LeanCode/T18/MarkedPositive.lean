import T18.MarkedData
import T18.Penalty
import CAP.PSD.Sound

/-! Numerical metadata and positive definiteness of all 247 endpoint blocks. -/
namespace Thomson18.Marked
open scoped RealInnerProductSpace
open Finset
noncomputable section

def endpoint : Fin 19 → Endpoint :=
  ![e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18]

theorem endpoint_ok (r : Fin 19) : verify (endpoint r) = true := by
  fin_cases r <;> [exact ok0; exact ok1; exact ok2; exact ok3; exact ok4; exact ok5; exact ok6; exact ok7; exact ok8; exact ok9; exact ok10; exact ok11; exact ok12; exact ok13; exact ok14; exact ok15; exact ok16; exact ok17; exact ok18]

def t₀ (r : Fin 19) : ℝ := ((endpoint r).knot : ℝ) / 100
def b₀ (r : Fin 19) : ℝ := ((endpoint r).bound : ℝ) / 2^52
def τ (r : Fin 19) : ℝ := ((endpoint r).tau : ℝ) / 2^52
def d₀ (r : Fin 19) : ℝ := ((endpoint r).slope : ℝ) / 10^15

def ell (r : Fin 19) (j : Fin 12) : ℝ :=
  (((endpoint r).leg.getD j.val 0) : ℝ) / 2^52

abbrev Ix (k : Fin 13) := Fin (params k.val).n

def block (r : Fin 19) (k : Fin 13) : Matrix (Ix k) (Ix k) ℝ :=
  (1/2^53:ℝ) •
    (CAP.PSD.gram (params k.val) (raw (endpoint r) k.val).1).map (Int.cast : ℤ → ℝ)

theorem block_pos (r : Fin 19) (k : Fin 13) : (block r k).PosDef :=
  let hc := (Bool.and_eq_true_iff.mp (endpoint_ok r)).2
  let h := checked_of_all (endpoint r) hc k.val k.isLt
  (CAP.PSD.check_sound (params k.val) (raw (endpoint r) k.val).1
    (raw (endpoint r) k.val).2 h).smul (show (0:ℝ) < 1/2^53 by positivity)

theorem ell_nonneg (r : Fin 19) (j : Fin 12) : 0 ≤ ell r j := by
  unfold ell
  positivity

theorem metadata_spec (r : Fin 19) :
    let d := endpoint r
    let t := d.knot.natAbs
    d.common ≤ 1 ∧ t < 100 ∧
    d.slope^2*(10000-t*t) ≤ 10^34 ∧ 10^34 < (d.slope+1)^2*(10000-t*t) ∧
    d.force.length = 12 ∧ d.leg.length = 12 ∧ d.blocks.length = 13 ∧
    d.bound = 662760248659118 := by
  simpa only [metadata, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc] using
    (Bool.and_eq_true_iff.mp (endpoint_ok r)).1

theorem bound_eq (r : Fin 19) : b₀ r = (662760248659118:ℝ)/2^52 :=
  congrArg (fun n : ℕ => (n:ℝ) / 2^52) (metadata_spec r).2.2.2.2.2.2.2

theorem bound_exceeds (r : Fin 19) : U < 816 * b₀ r := by
  norm_num [U, bound_eq]

theorem bound_uniform (r : Fin 19) : b₀ r = b₀ 0 := (bound_eq r).trans (bound_eq 0).symm

/-- The quadratic lower bound available on every full augmented block,
including the final one- or two-coordinate part used at the anchors. -/
theorem quad_nonneg (r : Fin 19) (k : Fin 13) (v : Ix k → ℝ) :
    0 ≤ ∑ i, ∑ j, v i * (block r k i j * v j) := by
  simpa only [star_trivial, dotProduct, Matrix.mulVec, mul_sum] using
    (block_pos r k).posSemidef.dotProduct_mulVec_nonneg v
end
end Thomson18.Marked

