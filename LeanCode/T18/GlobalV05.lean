import T18.GlobalProjection
import T18.GlobalPrice
import T18.Penalty

/-!
V05. Integer Legendre test. The checker uses unbounded integer arithmetic,
so an upper bound preventing machine overflow is unnecessary.
-/
noncomputable section
namespace Thomson18.Zonal
open Finset Matrix
open scoped RealInnerProductSpace

theorem chol_pos {ρ : Type} [Fintype ρ] (F : Matrix ρ Label ℤ) :
    ((Fᵀ * F).map (Int.cast : ℤ → ℝ)).PosSemidef :=
  let g := F.map (Int.cast : ℤ → ℝ)
  let e : (Fᵀ * F).map (Int.cast : ℤ → ℝ) = gᴴ * g :=
    Matrix.ext fun i j => by simp [Matrix.mul_apply, g]
  e.symm ▸ Matrix.posSemidef_conjTranspose_mul_self g

theorem chord_id {X : Configuration} (hx : Admissible X) (i j : Label) :
    1-‖X i-X j‖^2/2 = ⟪X i, X j⟫ := by
  rw [norm_sub_sq_real, hx.2, hx.2]
  ring

theorem chord_pos {X : Configuration} (hx : Admissible X) {i j : Label} (h : i < j) :
    0 < ‖X i - X j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hx.1.ne h.ne))

theorem cast_pairs (m : Label → Label → ℤ) :
    ((pairs m:ℤ):ℝ) = pairs (fun i j => (m i j : ℝ)) := by
  simp only [pairs, Int.cast_sum, apply_ite Int.cast, Int.cast_zero]

def accept (s : ℤ) : Prop := 120084467448 * 2^42 < s / 2^14 * 10^9

theorem accept_sound {s : ℤ} (hs : accept s) {e : ℝ} (he : (s:ℝ) ≤ 2^56 * e) : U < e :=
  let k : ℤ := s / 2^14
  let h1 : 120084467448 * 2^42 < (k:ℝ) * 10^9 := by
    exact_mod_cast (show 120084467448 * 2^42 < k * 10^9 from hs)
  let h2 : (k:ℝ) * 2^14 ≤ s := by
    exact_mod_cast (Int.ediv_mul_le s (show (2:ℤ)^14 ≠ 0 by decide))
  show 120084467448 / (10:ℝ)^9 < e from by linarith only [h1,h2,he]

variable {α β : Type} [Fintype α] [Fintype β] {ρ : α → Type} [∀ a, Fintype (ρ a)]

def total (F : ∀ a, Matrix (ρ a) Label ℤ) (m : Label → Label → ℤ) : ℤ :=
  pairs m - 2^26 * ∑ a, ∑ i, ((F a)ᵀ * F a) i i

/-- Factor ranks are arbitrary and may depend on degree. The integer lower bound
m(i,j) may be any lower bound of all active row scores. -/
theorem integer_bound (n : α → ℕ) (F : ∀ a, Matrix (ρ a) Label ℤ)
    (m : Label → Label → ℤ) (p : Label → Label → β → α → ℤ)
    (q : Label → Label → β → ℤ)
    {X : Configuration} (hx : Admissible X)
    (tab : ∀ i j, i < j → Table n ‖X i-X j‖ (p i j) (q i j))
    (hc : ∀ i j, i < j → ∀ k, m i j ≤
      score (fun a => ((F a)ᵀ * F a) i j) (p i j k) (q i j k)) :
    (total F m:ℝ) ≤ 2^56 * energy X :=
  let Z := fun a => ((F a)ᵀ * F a).map (Int.cast : ℤ → ℝ)
  let h := price_bound n Z (fun a => chol_pos (F a)) hx (2^26) (by positivity)
    (2^56) (fun i j => m i j) (fun i j hij => by
      simpa only [chord_id hx, Z, Matrix.map_apply] using
        price_le (tab i j hij) (chord_pos hx hij) _ (hc i j hij))
  by simpa only [total, Int.cast_sub, cast_pairs, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
    Int.cast_sum, Z, Matrix.map_apply] using h

theorem V05 (n : α → ℕ) (F : ∀ a, Matrix (ρ a) Label ℤ)
    (m : Label → Label → ℤ) (p : Label → Label → β → α → ℤ)
    (q : Label → Label → β → ℤ)
    {X : Configuration} (hx : Admissible X)
    (tab : ∀ i j, i < j → Table n ‖X i-X j‖ (p i j) (q i j))
    (hc : ∀ i j, i < j → ∀ k, m i j ≤
      score (fun a => ((F a)ᵀ * F a) i j) (p i j k) (q i j k))
    (h : accept (total F m)) : U < energy X :=
  accept_sound h (integer_bound n F m p q hx tab hc)

