import T18.AnchorsRecord
/-! # Eliminating the marked-frame square roots by homogeneity -/
noncomputable section
namespace Thomson18.Anchors
open Zonal Finset
open scoped RealInnerProductSpace

def liftedD (n k : ℕ) (z p : ℝ) : ℝ :=
  if k < n then (2 * ((k:ℝ)+1) * z * liftedD n (k+1) z p -
    (p-z^2) * liftedD n (k+2) z p) / μ n k
  else if k = n then top n n else 0
termination_by n-k

theorem homogeneous_D (n k : ℕ) (x a : ℝ) :
    liftedD n k (a*x) (a^2) = a^(n-k) * D n k x :=
  if h : k < n then
    have h1 : a*a^(n-(k+1)) = a^(n-k) := by
      rw [← pow_succ', show n - (k+1) + 1 = n-k by omega]
    have h2 : a^2 * a^(n-(k+2)) * D n (k+2) x = a^(n-k) * D n (k+2) x :=
      if hk : k+2 ≤ n then by rw [← pow_add, show 2+(n-(k+2)) = n-k by omega]
      else by simp [D_hi (not_le.mp hk)]
    by
      rw [liftedD, if_pos h, D_step h, homogeneous_D n (k+1), homogeneous_D n (k+2)]
      simp only [← mul_div_assoc]
      congr 1
      linear_combination 2 * ((k:ℝ)+1) * x * D n (k+1) x * h1 - (1-x^2) * h2
  else if he : k = n then by simp [liftedD, he, D_eq_top]
  else by rw [liftedD, if_neg h, if_neg he, D_hi (by omega), mul_zero]
termination_by n-k

def cosPoly : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 1
  | 1, r, _ => r
  | n+2, r, q => 2*r*cosPoly (n+1) r q - q*cosPoly n r q

theorem cosPoly_re (z : ℂ) : ∀ n, cosPoly n z.re z.normSq = (z^n).re
  | 0 => by simp [cosPoly]
  | 1 => by simp [cosPoly]
  | n+2 => by
    rw [cosPoly, cosPoly_re z (n+1), cosPoly_re z n, pow_step,
      Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]

def angle (m : ℕ) (u v p q : ℝ) :=
  cosPoly m (2*p*v^2 - q*(p-u^2)) ((q*(p-u^2))^2)

theorem scaled_angle (x : Point) (hx : ‖x‖ = 1) (m : ℕ) (a b : ℝ) :
    angle m (a*x 2) (b*x 0) (a^2) (b^2) =
      a^(2*m) * b^(2*m) * (az x ^ (2*m)).re :=
  let z := ((a^2*b^2 : ℝ):ℂ) * az x ^ 2
  have he : (az x).re^2 + (az x).im^2 = 1-(x 2)^2 := by
    simpa only [sq,Complex.normSq_apply] using az_norm hx
  have hr : z.re = 2*a^2*(b*x 0)^2 - b^2*(a^2-(a*x 2)^2) := by
    simp only [z, Complex.ofReal_re, Complex.ofReal_im, sq, Complex.mul_re, show x 0 = (az x).re from rfl]
    linear_combination -(a^2*b^2) * he
  have hn : z.normSq = (b^2*(a^2-(a*x 2)^2))^2 := by
    simp only [z, Complex.normSq_mul, map_pow, Complex.normSq_ofReal, az_norm hx]
    ring
  by
    rw [angle, ← hr, ← hn, cosPoly_re]
    simp only [z, mul_pow, ← pow_mul, ← Complex.ofReal_pow, Complex.re_ofReal_mul]

end Thomson18.Anchors

