import T18.AnchorsOpening

/-! # Retaining and completing the harmonic squares for a marked pair -/
noncomputable section
namespace Thomson18.Anchors
open Finset Zonal
open scoped RealInnerProductSpace ComplexConjugate

def reF (n k : ℕ) (x : Point) := D n k (x 2) * (az x ^ k).re
def imF (n k : ℕ) (x : Point) := D n k (x 2) * (az x ^ k).im
def wtF (n k : ℕ) := if k = 0 then (1:ℝ) else 2 * coef n k

theorem feat_prod (n k : ℕ) {x y : Point} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    reF n k x * reF n k y + imF n k x * imF n k y =
    D n k (x 2) * D n k (y 2) * Q k (x 2) (y 2) ⟪x,y⟫ := by
  rw [Q_point k hx hy]
  simp only [reF,imF]
  ring

theorem feat_sum (n : ℕ) {x y : Point} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ∀ k, S n k (x 2) (y 2) ⟪x,y⟫ =
      ∑ l ∈ range (k+1), wtF n l * (reF n l x * reF n l y + imF n l x * imF n l y)
  | 0 => by simp [S,wtF,reF,imF]
  | k+1 => by
      rw [sum_range_succ, ← feat_sum n hx hy k, S, feat_prod n (k+1) hx hy,
        wtF, if_neg (Nat.succ_ne_zero k)]
      ring

theorem feat_P (n : ℕ) {x y : Point} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    P n ⟪x,y⟫ = ∑ k ∈ range (n+1), wtF n k *
      (reF n k x * reF n k y + imF n k x * imF n k y) :=
  (addition n (mem_unit hx) (y 2) ⟪x,y⟫).symm.trans (feat_sum n hx hy n)

theorem squares (n : ℕ) (s : Finset Label) {Z : Configuration} (hz : ∀ i, ‖Z i‖ = 1) :
    (∑ i ∈ s, ∑ j ∈ s, P n ⟪Z i,Z j⟫) =
      ∑ k ∈ range (n+1), wtF n k *
        ((∑ i ∈ s, reF n k (Z i))^2 + (∑ i ∈ s, imF n k (Z i))^2) :=
  let v := fun i j k => wtF n k *
    (reF n k (Z i) * reF n k (Z j) + imF n k (Z i) * imF n k (Z j))
  calc
    _ = ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ range (n+1), v i j k :=
      sum_congr rfl fun i _ => sum_congr rfl fun j _ => feat_P n (hz i) (hz j)
    _ = ∑ i ∈ s, ∑ k ∈ range (n+1), ∑ j ∈ s, v i j k := sum_congr rfl fun _ _ => sum_comm
    _ = ∑ k ∈ range (n+1), ∑ i ∈ s, ∑ j ∈ s, v i j k := sum_comm
    _ = _ := sum_congr rfl fun k _ => by
      simp only [v, ← mul_sum, sum_add_distrib, ← sum_mul, sq]

theorem wtF_pos {n k : ℕ} (hk : k ≤ n) : 0 < wtF n k :=
  if h : k = 0 then by simp [wtF,h]
  else by
    rw [wtF, if_neg h, coef]
    exact mul_pos (by norm_num) (prod_pos fun _ hi =>
      inv_pos.mpr (μ_pos ((mem_range.mp hi).trans_le hk)))

theorem complete (v w x y : ℝ) (hv : 0 < v) :
    w*x - w^2 / (2*v) ≤ v/2 * (x^2+y^2) :=
  have h : 0 ≤ (v*x-w)^2 + (v*y)^2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  by
    field_simp
    linarith only [h]

def lin (n : ℕ) (w : ℕ → ℝ) (x : Point) := ∑ k ∈ range (n+1), w k * reF n k x
def cost (n : ℕ) (h : ℝ) (w : ℕ → ℝ) :=
  ∑ k ∈ range (n+1), (w k)^2 / (2*(h*wtF n k))

theorem mode (n : ℕ) (s : Finset Label) {Z : Configuration} (hz : ∀ i, ‖Z i‖ = 1)
    {h : ℝ} (hp : 0 < h) (w : ℕ → ℝ) :
    (∑ i ∈ s, lin n w (Z i)) - cost n h w ≤
      h/2 * (∑ i ∈ s, ∑ j ∈ s, P n ⟪Z i,Z j⟫) := by
  rw [squares n s hz, mul_sum, show (∑ i ∈ s, lin n w (Z i)) =
    ∑ k ∈ range (n+1), ∑ i ∈ s, w k * reF n k (Z i) from sum_comm, cost, ← sum_sub_distrib]
  exact sum_le_sum fun k hk => by
    rw [← mul_sum, ← mul_assoc (h / 2) (wtF n k), div_mul_eq_mul_div]
    exact complete _ _ _ _ (mul_pos hp (wtF_pos (Nat.le_of_lt_succ (mem_range.mp hk))))

end Thomson18.Anchors

