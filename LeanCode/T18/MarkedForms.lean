import T18.MarkedSum
import T18.GlobalFeatures
import CAP.Wsos.Value

/-! Full augmented root rows for §3.2. Every point contributes once in
the row indexed by its label. At a marked root the self row carries
the additional coordinates, including their minus signs. -/
namespace Thomson18.Marked
open scoped RealInnerProductSpace
open Finset
noncomputable section

open Labelled Matrix

def argument (u : ℝ) := (250*u+32)/218

def F (r : Fin 19) (t : ℝ) : ℝ :=
  ∑ j : Fin 12, (((endpoint r).force.getD j.val 0 : ℤ) : ℝ)/2^52 *
    CAP.Wsos.tV (argument t) j.val

def weights (r : Fin 19) (Y : Configuration) (i j : Label) := F r ⟪Y i,Y j⟫

def leg (r : Fin 19) (Y : Configuration) (i j : Label) :=
  ∑ l : Fin 12, ell r l * Zonal.P (l.val+1) ⟪Y i,Y j⟫

theorem leg_nonneg (r : Fin 19) {Y : Configuration} (hy : Admissible Y) :
    0 ≤ ∑ i, ∑ j, leg r Y i j :=
  let ho : ∀ n, 0 ≤ ∑ i, ∑ j, Zonal.P n ⟪Y i,Y j⟫ := fun n => by
    simpa [Matrix.vecMulVec] using Zonal.projection
      (posSemidef_vecMulVec_self_star (fun _ : Label => (1:ℝ))) hy.2 n
  calc
    _ ≤ ∑ l : Fin 12, ell r l * (∑ i, ∑ j, Zonal.P (l.val+1) ⟪Y i,Y j⟫) :=
      sum_nonneg fun l _ => mul_nonneg (ell_nonneg r l) (ho _)
    _ = ∑ l : Fin 12, ∑ i, ∑ j, ell r l * Zonal.P (l.val+1) ⟪Y i,Y j⟫ := by simp only [mul_sum]
    _ = ∑ i, ∑ l : Fin 12, ∑ j, ell r l * Zonal.P (l.val+1) ⟪Y i,Y j⟫ := sum_comm
    _ = _ := sum_congr rfl fun _ _ => sum_comm

abbrev Angle := Label → Label → ℂ

def feature (r : Fin 19) (Y : Configuration) (a b : Label) (θ : Angle)
    (i j : Label) (k : Fin 13) (z : Ix k) : ℂ :=
  let m := 13-k.val
  let w := (d₀ r * Real.sqrt (1-⟪Y a,Y b⟫^2))^k.val
  if i = j then
    if i = a ∨ i = b then
      if z.val = m then -(w:ℂ) else if z.val = m+1 then -(w:ℂ) * Complex.I else 0
    else 0
  else if z.val < m then
    (CAP.Wsos.tV (argument ⟪Y i,Y j⟫) z.val : ℝ) * (θ i j)^k.val
  else 0

def bil (r : Fin 19) (k : Fin 13) (u v : Ix k → ℝ) : ℝ :=
  ∑ i, ∑ j, u i * (block r k i j * v j)

theorem bil_total (r : Fin 19) (k : Fin 13) (u : Label → Ix k → ℝ) :
    0 ≤ ∑ i, ∑ j, bil r k (u i) (u j) :=
  let hr := quad_nonneg r k (fun a => ∑ i, u i a)
  let f := fun a b i j => u i a * (block r k a b * u j b)
  calc
    _ ≤ ∑ a, ∑ b, (∑ i, u i a) * (block r k a b * ∑ j, u j b) := hr
    _ = ∑ a, ∑ b, ∑ i, ∑ j, f a b i j :=
      sum_congr rfl fun a _ => sum_congr rfl fun b _ => by
        rw [sum_mul]
        simp only [f, mul_sum]
    _ = ∑ a, ∑ i, ∑ b, ∑ j, f a b i j := sum_congr rfl fun _ _ => sum_comm
    _ = ∑ i, ∑ a, ∑ b, ∑ j, f a b i j := sum_comm
    _ = ∑ i, ∑ a, ∑ j, ∑ b, f a b i j :=
      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
    _ = _ := sum_congr rfl fun _ _ => sum_comm

theorem bil_symm (r : Fin 19) (k : Fin 13) (u v : Ix k → ℝ) :
    bil r k u v = bil r k v u :=
  let he : ∀ a b, block r k a b = block r k b a := fun a b => by
    simpa using (block_pos r k).isHermitian.apply b a
  calc
    _ = ∑ a, ∑ b, v b * (block r k b a * u a) :=
      sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [he i j]; ring
    _ = _ := sum_comm

def angular (r : Fin 19) (Y : Configuration) (a b : Label) (θ : Angle)
    (i j h : Label) (k : Fin 13) :=
  let u := feature r Y a b θ i
  bil r k (fun z => (u j k z).re) (fun z => (u h k z).re) +
  bil r k (fun z => (u j k z).im) (fun z => (u h k z).im)

def full (r : Fin 19) (Y : Configuration) (a b : Label) (θ : Angle) (i j h : Label) :=
  (∑ k, angular r Y a b θ i j h k) + force Y (weights r Y) i j h

theorem full_positive (r : Fin 19) {Y : Configuration} (hs : Gap.Stationary Y)
    (a b : Label) (θ : Angle) (i : Label) : 0 ≤ ∑ j, ∑ h, full r Y a b θ i j h :=
  let u := feature r Y a b θ i
  let h₁ : ∀ k, 0 ≤ ∑ j, ∑ h, angular r Y a b θ i j h k := fun k => by
    simpa only [sum_add_distrib,angular,u] using add_nonneg
      (bil_total r k (fun j z => (u j k z).re)) (bil_total r k (fun j z => (u j k z).im))
  calc
    _ ≤ ∑ k, ∑ j, ∑ h, angular r Y a b θ i j h k := sum_nonneg fun k _ => h₁ k
    _ = ∑ j, ∑ k, ∑ h, angular r Y a b θ i j h k := sum_comm
    _ = ∑ j, ∑ h, ∑ k, angular r Y a b θ i j h k := sum_congr rfl fun _ _ => sum_comm
    _ = _ := by simp only [full, sum_add_distrib, force_zero hs, add_zero]

theorem full_symm (r : Fin 19) (Y : Configuration) (a b : Label) (θ : Angle)
    (i j h : Label) : full r Y a b θ i j h = full r Y a b θ i h j :=
  congrArg₂ (· + ·) (sum_congr rfl fun _ _ => congrArg₂ (· + ·)
    (bil_symm _ _ _ _) (bil_symm _ _ _ _)) (by simp only [force,add_comm])

theorem full_unmarked (r : Fin 19) (Y : Configuration) {a b : Label} (θ : Angle)
    {i : Label} (ha : i ≠ a) (hb : i ≠ b) (j : Label) :
    full r Y a b θ i i j = 0 :=
  let h : ∀ k z, feature r Y a b θ i i k z = 0 := fun _ _ => by simp [feature,ha,hb]
  by simp [full, angular, h, bil, (force_coincident Y (weights r Y) i j).1]
end
end Thomson18.Marked

