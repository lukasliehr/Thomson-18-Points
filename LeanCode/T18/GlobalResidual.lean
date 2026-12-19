import T18.GlobalC01
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Algebra.MvPolynomial.Funext

/-! Integer coefficient check for every Legendre order, by polynomial extensionality. -/
noncomputable section
namespace Thomson18.Zonal

def cleared : ℕ → Polynomial ℤ
  | 0 => 1
  | 1 => 2 * Polynomial.X
  | n+2 => 2 * (2*((n : Polynomial ℤ)+1)+1) * Polynomial.X * cleared (n+1)
      - 4 * ((n : Polynomial ℤ)+1)^2 * cleared n

theorem eval_cleared (u : ℝ) : ∀ n, Polynomial.aeval u (cleared n) = A n 0 u
  | 0 => by rw [cleared, map_one, A_zero]
  | 1 => by rw [cleared, map_mul, map_ofNat, Polynomial.aeval_X, A_first]
  | n+2 => by
      simp only [cleared, map_mul, map_add, map_sub, map_natCast, map_one, map_pow,
        map_ofNat, Polynomial.aeval_X, eval_cleared u (n+1), eval_cleared u n, A_rec]

def jet (n : ℕ) : ℕ → Polynomial ℤ
  | 0 => cleared n
  | k+1 => Polynomial.derivative (jet n k)

theorem eval_jet (n : ℕ) : ∀ k, k ≤ n → ∀ u : ℝ, Polynomial.aeval u (jet n k) = A n k u
  | 0, _, u => eval_cleared u n
  | k+1, h, u =>
    let ih := funext (eval_jet n k (Nat.le_of_succ_le h))
    let hd : HasDerivAt (A n k) (Polynomial.aeval u (jet n (k+1))) u :=
      ih ▸ (jet n k).hasDerivAt_aeval u
    hd.unique (A_deriv (Nat.le_of_succ_le h) u)

open MvPolynomial

abbrev Tri := MvPolynomial (Fin 3) ℤ

def tang : ℕ → Tri
  | 0 => 1
  | 1 => X 2 - X 0 * X 1
  | k+2 => 2*(X 2 - X 0 * X 1)*tang (k+1) -
      ((1-X 0^2)*(1-X 1^2))*tang k

theorem eval_tang (z : Fin 3 → ℝ) : ∀ k, aeval z (tang k) = Q k (z 0) (z 1) (z 2)
  | 0 => by simp [tang, Q]
  | 1 => by simp [tang, Q]
  | k+2 => by simp only [tang, map_mul, map_sub, map_one, map_ofNat, map_pow,
      aeval_X, eval_tang z k, eval_tang z (k+1), Q_step]

def jetAt (n k : ℕ) (i : Fin 3) : Tri := Polynomial.aeval (X i) (jet n k)

theorem eval_jetAt (z : Fin 3 → ℝ) {n k : ℕ} (h : k ≤ n) (i : Fin 3) :
    aeval z (jetAt n k i) = A n k (z i) := by
  rw [jetAt, ← Polynomial.aeval_algHom_apply, aeval_X, eval_jet n k h]

def series (n : ℕ) : ℕ → Tri
  | 0 => weight n 0 * jetAt n 0 0 * jetAt n 0 1
  | k+1 => series n k +
    2 * weight n (k+1) * tang (k+1) * jetAt n (k+1) 0 * jetAt n (k+1) 1

theorem eval_series (z : Fin 3 → ℝ) (n : ℕ) : ∀ k, k ≤ n →
    aeval z (series n k) = rhs n k (z 0) (z 1) (z 2)
  | 0, h => by simp only [series, rhs, map_mul, map_natCast, eval_jetAt z h]
  | k+1, h => by
    simp only [series, rhs, map_add, map_mul, map_natCast, map_ofNat, eval_tang,
      eval_series z n k (Nat.le_of_succ_le h), eval_jetAt z h]

/-- The final polynomial named ans in cap/addition.py. -/
def residual (n : ℕ) : Tri :=
  -((2*n).factorial * (2^n * n.factorial : Tri) * jetAt n 0 2) + series n n

theorem eval_residual (n : ℕ) (z : Fin 3 → ℝ) (h : z 0 ∈ Set.Icc (-1 : ℝ) 1) :
    aeval z (residual n) = 0 := by
  simpa only [residual, map_add, map_neg, map_mul, map_ofNat, map_pow, map_natCast,
    eval_jetAt z (Nat.zero_le n), eval_series z n n le_rfl, scale, fact] using C01 n h (z 1) (z 2)

theorem residual_zero (n : ℕ) : residual n = 0 :=
  let f := algebraMap ℤ ℝ
  let hf : Function.Injective f := Int.cast_injective
  MvPolynomial.map_injective f hf
    (MvPolynomial.funext_set (fun _ => Set.Icc (-1:ℝ) 1) (fun _ => Set.Icc_infinite (by norm_num))
      fun z hz =>
        calc
          _ = aeval z (residual n) := (eval₂_eq_eval_map f z (residual n)).symm
          _ = 0 := eval_residual n z (hz 0 (Set.mem_univ _))
          _ = _ := by simp)

theorem C01_coefficients (n : ℕ) (d : Fin 3 →₀ ℕ) : coeff d (residual n) = 0 := by
  rw [residual_zero, coeff_zero]

