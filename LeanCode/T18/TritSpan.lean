import T18.FactorCorrection

/-! Transport an already checked price to another pair of dot products
on the same interval. The price loss is a quadratic in the scalar product.
Its three Bernstein coefficients suffice on the entire original interval. -/
noncomputable section
namespace Thomson18.Correction.Span
open Prices
set_option Elab.async false
set_option maxHeartbeats 450000

def denom (k : ℕ) : ℤ := 1000 * (loD k : ℤ)
def leftEnd (k : ℕ) : ℤ := (loN k : ℤ) - denom k
def rightEnd (k : ℕ) : ℤ := ((hiN k:ℤ) - 1000) * loD k

def form (k : ℕ) (du dv dp x y : ℤ) : ℤ :=
  dp * (denom k)^2 + 2^38 * (du * (x+y) * denom k + dv * (3*x*y - (denom k)^2))

def passes (k : ℕ) (du dv dp : ℤ) : Bool :=
  decide (0 ≤ form k du dv dp (leftEnd k) (leftEnd k)) &&
  decide (0 ≤ form k du dv dp (leftEnd k) (rightEnd k)) &&
  decide (0 ≤ form k du dv dp (rightEnd k) (rightEnd k))

def quad (a b c x y : ℝ) := a*(x+y) + b*x*y + c

theorem between {a b c x ℓ r z : ℝ} (hl : ℓ ≤ z) (hu : z ≤ r)
    (h₁ : 0 ≤ quad a b c x ℓ) (h₂ : 0 ≤ quad a b c x r) :
    0 ≤ quad a b c x z := by
  unfold quad at *
  rcases le_total 0 (a+b*x) with h|h
  · linarith only [h₁,mul_nonneg h (sub_nonneg.mpr hl)]
  · linarith only [h₂,mul_nonpos_of_nonpos_of_nonneg h (sub_nonneg.mpr hu)]

theorem diagonal {a b c ℓ r z : ℝ} (hl : ℓ ≤ z) (hu : z ≤ r)
    (h₁ : 0 ≤ quad a b c ℓ ℓ) (h₂ : 0 ≤ quad a b c ℓ r)
    (h₃ : 0 ≤ quad a b c r r) :
    0 ≤ quad a b c z z := by
  have swap (x y : ℝ) : quad a b c x y = quad a b c y x := by unfold quad; ring
  refine between hl hu ?_ ?_
  · rw [swap z ℓ]
    exact between hl hu h₁ h₂
  · rw [swap z r]
    exact between hl hu (h₂.trans_eq (swap ℓ r)) h₃

theorem in_span {k : ℕ} {z : ℝ} (h : Inside k z) :
    (leftEnd k:ℝ) ≤ (denom k:ℝ)*z ∧ (denom k:ℝ)*z ≤ (rightEnd k:ℝ) := by
  have hi := mul_le_mul_of_nonneg_right h.2 (Nat.cast_nonneg (α := ℝ) (loD k))
  unfold leftEnd rightEnd denom
  push_cast
  constructor
  · linarith only [h.1]
  · linarith only [hi]

def scaled (k : ℕ) (du dv dp : ℤ) :=
  quad ((2:ℝ)^38 * du * denom k) (2^38 * (dv:ℝ)*3)
    (((dp:ℝ) - 2^38 * (dv:ℝ)) * (denom k:ℝ)^2)

theorem form_real (k : ℕ) (du dv dp x y : ℤ) :
    (form k du dv dp x y:ℝ) = scaled k du dv dp x y := by
  unfold form scaled quad
  push_cast
  ring

theorem lower {k : ℕ} {du dv dp : ℤ} {z : ℝ}
    (h : passes k du dv dp = true) (hz : Inside k z) :
    0 ≤ scaled k du dv dp ((denom k:ℝ)*z) ((denom k:ℝ)*z) := by
  have lift (x y : ℤ) (p : 0 ≤ form k du dv dp x y) :
      0 ≤ scaled k du dv dp x y :=
    (show (0:ℝ) ≤ (form k du dv dp x y:ℝ) by exact_mod_cast p).trans_eq (form_real _ _ _ _ _ _)
  simp only [passes,Bool.and_eq_true,decide_eq_true_eq] at h
  have h₀ := in_span hz
  exact diagonal h₀.1 h₀.2 (lift _ _ h.1.1) (lift _ _ h.1.2) (lift _ _ h.2)

theorem difference (k : ℕ) (s t p u v q : ℤ) (z : ℝ) :
    scaled k (s-u) (t-v) (p-q) ((denom k:ℝ)*z) ((denom k:ℝ)*z) =
      (denom k:ℝ)^2 * ((p:ℝ)+offset s t z-((q:ℝ)+offset u v z)) := by
  unfold scaled quad offset
  push_cast
  ring

theorem transport {c : Column} {k : ℕ} {s t p u v q : ℤ}
    (hs : Bound c k s t p) (h : passes k (s-u) (t-v) (p-q) = true) :
    Bound c k u v q := by
  intro z hz
  have hq := lower h hz
  rw [difference] at hq
  have hd : (0:ℝ) < (denom k:ℝ) := by
    unfold denom
    push_cast
    exact mul_pos (by norm_num) (loD_pos k)
  have hb := nonneg_of_mul_nonneg_right hq (sq_pos_of_pos hd)
  exact (sub_nonneg.mp hb).trans (hs z hz)

#print axioms transport
end Thomson18.Correction.Span
