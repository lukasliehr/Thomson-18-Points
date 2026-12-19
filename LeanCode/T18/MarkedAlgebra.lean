import T18.MarkedOrdered
import T18.MarkedPowers

/-! Split the marked lower comparison into P and Q multiplied by the
positive square root of the Gram determinant. The normal orientation
is a separate sign multiplying Q. -/
namespace Thomson18.Marked
open scoped RealInnerProductSpace
open Finset
noncomputable section

def offset (r : Fin 19) (t u v c : ℝ) :=
  let d := endpoint r
  L r t u v + (816 * τ r)/16 +
  ((d.opening:ℝ)/2^52) *
    ((chord u)^3*(v - t*u) + (chord v)^3*(u-t*v) + (1+t)*chord t/16) +
  ((d.charge:ℝ)/2^52) * (c - (d.common:ℝ)/16)

def mutualCost (r : Fin 19) (t : ℝ) :=
  (4 * (∑ k, RC r k t * (d₀ r * (1-t^2))^k.val) +
    2 * (∑ k, tail r k * ((d₀ r)^2 * (1-t^2))^k.val)) / 16

def Ppart (r : Fin 19) (t u v c : ℝ) :=
  let D := det u v t
  offset r t u v c - 2 * (∑ k, ReTerm r t u v D k) -
    2 * (∑ k, ReTerm r t v u D k) - mutualCost r t

def Qpart (r : Fin 19) (t u v : ℝ) :=
  let D := det u v t
  ((endpoint r).normal:ℝ)/2^52 * d₀ r * ((chord u)^3 + (chord v)^3) -
    2 * (∑ k, ImTerm r t u v D k) - 2 * (∑ k, ImTerm r t v u D k)

private theorem normal_cancel {w : ℝ} (hw : 0 < w) (a b z : ℝ) :
    a*w*(b*(z/w)) = a*b*z := by field_simp

theorem split_value (r : Fin 19) {t u v σ : ℝ} (c : ℝ) (ht : 0 < rad t)
    (hd : 0 ≤ det u v t) (hσ : σ = -1 ∨ σ = 1) :
    Lstar r t u v σ c =
      Ppart r t u v c + Qpart r t u v * (σ * Real.sqrt (det u v t)) :=
  let z := σ * Real.sqrt (det u v t)
  let hz : z^2 = det u v t := by
    rw [show z = σ * Real.sqrt (det u v t) from rfl, mul_pow, Real.sq_sqrt hd,
      show σ^2=1 from by rcases hσ with h|h <;> norm_num [h], one_mul]
  by
    simp only [Lstar,bonus,normalScalar, correctionVal, linear_eq r ht u v _ hz,
      linear_eq r ht v u _ hz, mutual_eq r ht, constant_eq r ht, normal_cancel ht,
      Ppart,offset,Qpart,mutualCost,z]
    ring

theorem knot_bounds (r : Fin 19) : -1 < t₀ r ∧ t₀ r < 1 :=
  let h := (metadata_spec r).2.1
  let hn : |((endpoint r).knot:ℝ)| < 100 := by
    exact_mod_cast (show |(endpoint r).knot| < 100 from abs_lt.mpr ⟨by omega,by omega⟩)
  let he := abs_lt.mp hn
  by unfold t₀; constructor <;> linarith only [he.1,he.2]

theorem rad_positive {p q : Fin 19} {t : ℝ} (hl : t₀ p ≤ t) (hr : t ≤ t₀ q) :
    0 < rad t :=
  let ha := (knot_bounds p).1.trans_le hl
  let hb := hr.trans_lt (knot_bounds q).2
  Real.sqrt_pos.mpr (by nlinarith [mul_pos (sub_pos.mpr ha) (sub_pos.mpr hb)])

def Pmix (p q : Fin 19) (t u v c : ℝ) :=
  blend p q t (Ppart p t u v c) (Ppart q t u v c)

def Qmix (p q : Fin 19) (t u v σ : ℝ) :=
  σ * blend p q t (Qpart p t u v) (Qpart q t u v)

theorem split_blend {p q : Fin 19} {t u v σ : ℝ} (c : ℝ) (hl : t₀ p ≤ t)
    (hr : t ≤ t₀ q) (hd : 0 ≤ det u v t) (hσ : σ = -1 ∨ σ = 1) :
    blend p q t (Lstar p t u v σ c) (Lstar q t u v σ c) =
      Pmix p q t u v c + Qmix p q t u v σ * Real.sqrt (det u v t) := by
  rw [split_value p c (rad_positive hl hr) hd hσ, split_value q c (rad_positive hl hr) hd hσ]
  unfold Pmix Qmix blend
  ring

def SplitTest : Prop :=
  ∀ m p q, Adjacent m p q → ∀ t u v σ c : ℝ, t₀ p ≤ t → t ≤ t₀ q →
    Interval u → Interval v → 0 ≤ det u v t → Cases m u v σ c →
      0 ≤ Pmix p q t u v c + Qmix p q t u v σ * Real.sqrt (det u v t)

theorem bands_of_split (h : SplitTest) : BandTest :=
  fun m p q he t u v σ c hl hr hu hv hd hc =>
    let hσ : σ = -1 ∨ σ = 1 := hc.elim (fun e => Or.inr e.2.2.2.2) (fun e => e.2.2)
    (h m p q he t u v σ c hl hr hu hv hd hc).trans_eq (split_blend c hl hr hd hσ).symm
end
end Thomson18.Marked

