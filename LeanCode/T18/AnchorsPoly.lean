import T18.AnchorsHomogeneous

/-! # Real polynomial part of the opening test -/
noncomputable section
namespace Thomson18.Anchors
open Finset
open scoped RealInnerProductSpace

def Record.polyTerm (R : Record) (n k : ℕ) (u v p q : ℝ) :=
  if k % 2 = 0 then
    R.ws n k * liftedD (n+1) k u p * angle (k/2) u v p q
  else 0

def Record.polyLin (R : Record) (u v p q : ℝ) :=
  ∑ n ∈ range R.d, ∑ k ∈ range (n+2), R.polyTerm n k u v p q

def Record.costTerm (R : Record) (n k : ℕ) (p q : ℝ) :=
  if k % 2 = 0 then
    (R.ws n k)^2 * p^(n+1)*q^k / (2*(R.h n * wtF (n+1) k))
  else 0

def Record.polyCost (R : Record) (p q : ℝ) :=
  120*R.b - 8*(∑ n ∈ range R.d, R.h n) -
    ∑ n ∈ range R.d, ∑ k ∈ range (n+2), R.costTerm n k p q

theorem scale_product (n k : ℕ) (hk : k ≤ n) (a b w : ℝ) (x : Point) (hx : ‖x‖ = 1)
    (e : k % 2 = 0) :
    w * liftedD n k (a*x 2) (a^2) * angle (k/2) (a*x 2) (b*x 0) (a^2) (b^2) =
    (w*a^n*b^k)*reF n k x :=
  have he : 2*(k/2) = k := by omega
  calc
    _ = w * (a^(n-k) * Zonal.D n k (x 2)) *
        (a^k * b^k * (Zonal.az x ^ k).re) := by
      rw [homogeneous_D, scaled_angle x hx, he]
    _ = _ := by
      rw [reF, show a^n = a^(n-k) * a^k from by rw [← pow_add, Nat.sub_add_cancel hk]]
      ring

theorem lifted_linear (R : Record) {t : ℝ} (hl : -1 < t) (hu : t < 1) (x : Point)
    (hx : ‖x‖ = 1) :
    R.polyLin (Real.sqrt ((1+t)/2) * x 2) (Real.sqrt ((1-t)/2) * x 0)
      ((1+t)/2) ((1-t)/2) = totalLin R.d (R.scaled t) x :=
  have hp := Real.sq_sqrt (show (0:ℝ) ≤ (1+t)/2 by linarith)
  have hq := Real.sq_sqrt (show (0:ℝ) ≤ (1-t)/2 by linarith)
  sum_congr rfl fun n _ => sum_congr rfl fun k hk =>
    if he : k % 2 = 0 then
      have hs := scale_product (n+1) k (Nat.le_of_lt_succ (mem_range.mp hk))
        (Real.sqrt ((1+t)/2)) (Real.sqrt ((1-t)/2)) (R.ws n k) x hx he
      by simpa only [Record.polyTerm,Record.scaled,if_pos he,hp,hq] using hs
    else by simp [Record.polyTerm,Record.scaled,he]

theorem lifted_cost (R : Record) {t : ℝ} (hl : -1 < t) (hu : t < 1) :
    R.polyCost ((1+t)/2) ((1-t)/2) = baseCost R.d R.b R.h (R.scaled t) :=
  have hp := Real.sq_sqrt (show (0:ℝ) ≤ (1+t)/2 by linarith)
  have hq := Real.sq_sqrt (show (0:ℝ) ≤ (1-t)/2 by linarith)
  have hpw (x : ℝ) (n : ℕ) : (x^n)^2 = (x^2)^n := by rw [←pow_mul, mul_comm, pow_mul]
  congrArg (120*R.b - 8*(∑ n ∈ range R.d, R.h n) - ·)
    (sum_congr rfl fun n _ => sum_congr rfl fun k _ =>
      if he : k % 2 = 0 then by
        simp only [Record.costTerm,Record.scaled,if_pos he,mul_pow,
          hpw (Real.sqrt ((1+t)/2)) (n+1), hpw (Real.sqrt ((1-t)/2)) k,hp,hq]
      else by simp [Record.costTerm,Record.scaled,he])

variable {X : Configuration} {i j : Label}
theorem coord_avg (hl : -1 < ⟪X i,X j⟫) (k : Label) :
    Real.sqrt ((1+⟪X i,X j⟫)/2) * frame X i j k 2 = (⟪X i,X k⟫+⟪X j,X k⟫)/2 :=
  have hp : 0 < (1+⟪X i,X j⟫)/2 := by linarith
  show Real.sqrt _ * ⟪bisector (X i) (X j), X k⟫ = _ from by
    rw [bisector, real_inner_smul_left, inner_add_left]
    field_simp

theorem coord_diff (hu : ⟪X i,X j⟫ < 1) (k : Label) :
    Real.sqrt ((1-⟪X i,X j⟫)/2) * frame X i j k 0 = (⟪X i,X k⟫-⟪X j,X k⟫)/2 :=
  have hp : 0 < (1-⟪X i,X j⟫)/2 := by linarith
  show Real.sqrt _ * ⟪axisDiff (X i) (X j), X k⟫ = _ from by
    rw [axisDiff, real_inner_smul_left, inner_sub_left]
    field_simp

end Thomson18.Anchors

