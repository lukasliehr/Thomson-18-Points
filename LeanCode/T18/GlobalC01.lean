import T18.GlobalAddition
import T18.GlobalFactors

/-!
C01. The residual evaluated by `cap/addition.py`, with integer factorial
quotients. The degree bound 24 is unnecessary. Polynomial equality holds
on every triple of products, including all endpoints.
-/
noncomputable section
namespace Thomson18.Zonal

def scale (n : ℕ) : ℝ := 2^n * fact n
def A (n k : ℕ) (x : ℝ) : ℝ := scale n * D n k x

theorem A_deriv {n k : ℕ} (h : k ≤ n) (x : ℝ) : HasDerivAt (A n k) (A n (k+1) x) x :=
  (D_deriv h x).const_mul (scale n)

theorem A_zero (x : ℝ) : A 0 0 x = 1 := by
  simp [A, scale, fact_zero, D_eq_top, top]

theorem A_first (x : ℝ) : A 1 0 x = 2*x :=
  (congrArg (scale 1 * ·) (P_first x)).trans (by simp [scale, fact])

theorem A_rec (n : ℕ) (x : ℝ) :
    A (n+2) 0 x = 2 * (2*((n:ℝ)+1)+1) * x * A (n+1) 0 x -
      4 * ((n:ℝ)+1)^2 * A n 0 x := by
  linear_combination (norm := (simp only [A, scale, P, show n+2=n+1+1 from rfl, pow_succ,
    fact_step, Nat.cast_add, Nat.cast_one]; ring))
      4 * 2^n * ((n:ℝ)+1) * fact n * legendre_rec n x

def weight (n k : ℕ) : ℕ :=
  ((2*n).factorial / (n+k).factorial) * (n-k).factorial

theorem weight_eq {n k : ℕ} (h : k ≤ n) : (weight n k : ℝ) = fact (2*n) * coef n k :=
  let hd : (n+k).factorial ∣ (2*n).factorial :=
    Nat.factorial_dvd_factorial (by omega)
  let e : (((2*n).factorial / (n+k).factorial : ℕ) : ℝ) * fact (n+k) = fact (2*n) :=
    (Nat.cast_mul _ _).symm.trans (congrArg Nat.cast (Nat.div_mul_cancel hd))
  by rw [weight, Nat.cast_mul, ← e, mul_assoc, mul_comm (fact (n+k)), fact_coef k h, fact]

def rhs (n : ℕ) : ℕ → ℝ → ℝ → ℝ → ℝ
  | 0, u, v, _ => weight n 0 * A n 0 u * A n 0 v
  | k+1, u, v, w => rhs n k u v w +
      2 * weight n (k+1) * Q (k+1) u v w * A n (k+1) u * A n (k+1) v

theorem rhs_eq (n : ℕ) (u v w : ℝ) : ∀ k, k ≤ n →
    rhs n k u v w = fact (2*n) * scale n ^ 2 * S n k u v w
  | 0, h => by simp only [rhs, S, weight_eq h, coef, Finset.prod_range_zero, A]; ring
  | k+1, h => by
      rw [rhs, rhs_eq n u v w k (Nat.le_of_succ_le h), weight_eq h, S, A, A]
      ring

/-- Every residual vanishes. This is the cleared addition formula for
every degree (in particular for every n ≤ 24) with the exact integer weights. -/
theorem C01 (n : ℕ) {u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) (v w : ℝ) :
    -(fact (2*n) * scale n * A n 0 w) + rhs n n u v w = 0 := by
  rw [rhs_eq n u v w n le_rfl, addition n hu, A, P]
  ring

