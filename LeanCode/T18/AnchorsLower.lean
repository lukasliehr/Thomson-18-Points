import T18.AnchorsHarmonic

/-! # Energy estimate on the sixteen unmarked points -/
noncomputable section
namespace Thomson18.Anchors
open Finset Zonal
open scoped RealInnerProductSpace

def minor (d : ℕ) (b : ℝ) (h : ℕ → ℝ) (u : ℝ) :=
  b + ∑ n ∈ range d, h n * P (n+1) u

def totalLin (d : ℕ) (w : ℕ → ℕ → ℝ) (x : Point) :=
  ∑ n ∈ range d, lin (n+1) (w n) x

def baseCost (d : ℕ) (b : ℝ) (h : ℕ → ℝ) (w : ℕ → ℕ → ℝ) :=
  120*b - 8*(∑ n ∈ range d, h n) - ∑ n ∈ range d, cost (n+1) (h n) (w n)

variable {i j : Label} {X Z : Configuration}

theorem minor_sum (s : Finset Label) (d : ℕ) (b : ℝ) (h : ℕ → ℝ) (Z : Configuration)
    (hc : s.card = 16) :
    (∑ i ∈ s, ∑ j ∈ s, minor d b h ⟪Z i,Z j⟫) =
      256*b + ∑ n ∈ range d, h n * (∑ i ∈ s, ∑ j ∈ s, P (n+1) ⟪Z i,Z j⟫) :=
  let f := fun i j n => h n * P (n+1) ⟪Z i,Z j⟫
  have hc' : (∑ _i ∈ s, ∑ _j ∈ s, b) = 256*b := by
    simp [hc,nsmul_eq_mul]
    ring
  calc
    _ = 256*b + ∑ i ∈ s, ∑ j ∈ s, ∑ n ∈ range d, f i j n := by
      simp only [minor,sum_add_distrib,hc',f]
    _ = 256*b + ∑ i ∈ s, ∑ n ∈ range d, ∑ j ∈ s, f i j n :=
      congrArg (256*b + ·) (sum_congr rfl fun _ _ => sum_comm)
    _ = 256*b + ∑ n ∈ range d, ∑ i ∈ s, ∑ j ∈ s, f i j n :=
      congrArg (256*b + ·) sum_comm
    _ = _ := by simp only [f,mul_sum]

theorem minor_estimate (ha : Admissible X) (hij : i ≠ j)
    (hz : ∀ k, ‖Z k‖ = 1) (he : ∀ k l, ⟪X k,X l⟫ = ⟪Z k,Z l⟫)
    {d : ℕ} {b : ℝ} {h : ℕ → ℝ}
    (hm : ∀ r : ℝ, 0 < r → r ≤ 2 → minor d b h (1-r^2/2) ≤ r⁻¹) :
    256*b + (∑ n ∈ range d, h n *
      (∑ k ∈ rest i j, ∑ l ∈ rest i j, P (n+1) ⟪Z k,Z l⟫)) ≤
      2 * remaining X i j + 16 * (b + ∑ n ∈ range d, h n) :=
  let s := rest i j
  let m := b + ∑ n ∈ range d, h n
  have step : ∀ k l : Label, minor d b h ⟪Z k,Z l⟫ ≤ price X k l + if k = l then m else 0 :=
    fun k l =>
      if e : k = l then by simp [e,minor,hz,P_one,price_self,m]
      else by simpa only [if_neg e, add_zero, price, ← he, chord ha] using
        (hm _ (chord_pos ha e) (chord_upper ha k l))
  have diag : (∑ k ∈ s, ∑ l ∈ s, if k = l then m else 0) = 16 * m :=
    calc
      _ = ∑ _k ∈ s, m := sum_congr rfl fun k hk => by simp [hk]
      _ = _ := by simp [s,rest_card hij,nsmul_eq_mul]
  calc
    _ = ∑ k ∈ s, ∑ l ∈ s, minor d b h ⟪Z k,Z l⟫ := (minor_sum s d b h Z (rest_card hij)).symm
    _ ≤ ∑ k ∈ s, ∑ l ∈ s, (price X k l + if k = l then m else 0) :=
      sum_le_sum fun k _ => sum_le_sum fun l _ => step k l
    _ = _ := by
      simp only [sum_add_distrib,diag]
      simp only [remaining,m,s]
      ring

theorem remaining_lower (ha : Admissible X) (hij : i ≠ j)
    (hz : ∀ k, ‖Z k‖ = 1) (he : ∀ k l, ⟪X k,X l⟫ = ⟪Z k,Z l⟫)
    {d : ℕ} {b : ℝ} {h : ℕ → ℝ}
    (hm : ∀ r : ℝ, 0 < r → r ≤ 2 → minor d b h (1-r^2/2) ≤ r⁻¹)
    (w : ℕ → ℕ → ℝ)
    (hp : ∀ n ∈ range d, 0 < h n ∨ (h n = 0 ∧ ∀ k, w n k = 0)) :
    baseCost d b h w + (∑ k ∈ rest i j, totalLin d w (Z k)) ≤ remaining X i j :=
  have hu := minor_estimate ha hij hz he hm
  have step : ∀ n ∈ range d,
      (∑ k ∈ rest i j, lin (n+1) (w n) (Z k)) - cost (n+1) (h n) (w n) ≤
        h n/2 * (∑ k ∈ rest i j, ∑ l ∈ rest i j, P (n+1) ⟪Z k,Z l⟫) :=
    fun n hn => (hp n hn).elim (fun hpos => mode (n+1) _ hz hpos (w n))
      fun hzero => by simp [hzero.1,hzero.2,lin,cost]
  have hb := sum_le_sum step
  by
    rw [baseCost, show (∑ k ∈ rest i j, totalLin d w (Z k)) =
      ∑ n ∈ range d, ∑ k ∈ rest i j, lin (n+1) (w n) (Z k) from sum_comm]
    simp only [sum_sub_distrib, div_mul_eq_mul_div, ← sum_div] at hb
    linarith only [hu,hb]

end Thomson18.Anchors

