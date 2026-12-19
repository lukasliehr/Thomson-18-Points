import T18.Histogram
import T18.HistogramPacked
import T18.DrawingCountCode

/-! Compact radial proof interface. The scalar comparison is checked in
the chord coordinate x. Its signed polynomial is evaluated at two integers
to identify the packed coefficients before Lean4CAP's cut check. -/
noncomputable section
namespace Thomson18.Histogram
open scoped RealInnerProductSpace Classical
open Finset CAP.Wsos CAP.ThreePoint Labelled DrawingCounts DrawingCounts.Triple Crossing

namespace Uni
open CAP.UniPos
open DrawingCounts.Triple.Trial.Code (value value_val coefficient coefficient_val)

def x : R := R.onevar 0
def t : R := R.nat 1 - R.divide (x^2) 2
def coord (a : Bool) : R :=
  if a then R.divide (R.nat 443 - R.nat 500 * x^2) 187
  else R.divide (R.nat 263 - R.nat 100 * x^2) 137

theorem x_val (y : ℝ) : x.val y y y = y := by simp [x]
theorem t_val (y : ℝ) : t.val y y y = 1-y^2/2 := by
  rw [t,R.val_sub,R.val_nat,R.val_div _ _ (by decide : 0 < 2),
    R.val_pow,x_val,Nat.cast_one,Nat.cast_ofNat]

theorem coord_val (a : Bool) (y : ℝ) :
    (coord a).val y y y = scale a (1-y^2/2) := by
  cases a <;> norm_num [coord,scale,hi,lo,x_val,
    R.val_div _ _ (by decide : 0 < 187), R.val_div _ _ (by decide : 0 < 137)] <;> ring

def residual (r : Index) (a : Bool) : Fin 3 → R :=
  let d := rad r a
  let f := value d.st (coord a)
  let g := value d.h (coord a) - coefficient d.ep
  let q := value d.q (coord a)
  let e := coefficient d.er
  ![R.nat 1 + (R.nat 1+t)*f - x*g, R.nat 1 - x^3*(q-e), x^3*(q+e) - R.nat 1]

theorem residual₀ (r : Index) (a : Bool) (y : ℝ) :
    (residual r a 0).val y y y =
    1+(1+(1-y^2/2))*fn r a (1-y^2/2) - y*term r a (1-y^2/2) := by
  simp [residual,R.val_sub,R.val_add,R.val_mul,R.val_nat,x_val,t_val,
    value_val,coefficient_val,coord_val,fn,term]

theorem residual₁ (r : Index) (a : Bool) (y : ℝ) :
    (residual r a 1).val y y y =
    1-y^3*(deriv r a (1-y^2/2)-radius r a) := by
  simp [residual,x_val,value_val,coefficient_val,coord_val,deriv,radius]

theorem residual₂ (r : Index) (a : Bool) (y : ℝ) :
    (residual r a 2).val y y y =
    y^3*(deriv r a (1-y^2/2)+radius r a)-1 := by
  simp [residual,x_val,value_val,coefficient_val,coord_val,deriv,radius]

def lower (a : Bool) : ℕ := if a then 512 else 1260
def upper (a : Bool) : ℕ := if a then 1260 else 4000

theorem within_sq {a : Bool} {y : ℝ} (hy : 1-y^2/2 ∈ domain a) :
    (lower a:ℝ) ≤ 1000*y^2 ∧ 1000*y^2 ≤ upper a := by
  cases a <;> norm_num [lower,upper,domain,lo,hi] at hy ⊢ <;>
    constructor <;> linarith only [hy.1,hy.2]

structure Cert where
  n : ℕ
  w : ℕ
  v : ℕ
  s : ℕ
  data : ℕ
  start : ℕ
  cuts : List ℕ
  den : ℕ

def Cert.par (c : Cert) : PParams := ⟨c.n,c.w,c.w,c.v,c.s,0,0⟩

def Cert.valid (c : Cert) (a : Bool) (f : R) : Bool :=
  let endPt := lastCut c.start c.cuts
  let M := 2^c.s
  (Nat.ble 1 c.den && Nat.ble (1000*c.start^2) (lower a*M^2) &&
    Nat.ble (upper a*M^2) (1000*endPt^2) && checkPoly c.par c.data c.start c.cuts) &&
    same 1024 (R.nat c.den * f) (via c.par c.data x)

theorem Cert.sound (c : Cert) {a : Bool} {f : R} (h : c.valid a f = true)
    {y : ℝ} (hy : 0 < y) (ht : 1-y^2/2 ∈ domain a) :
    0 ≤ f.val y y y := by
  simp only [Cert.valid,Bool.and_eq_true,Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨hd,hl⟩,hu⟩,hp⟩,he⟩ := h
  have hc := within_sq ht
  have hm : (0:ℝ) < 2^c.s := by positivity
  have h₁ : (1000:ℝ)*(c.start:ℝ)^2 ≤ (lower a:ℝ)*(2^c.s)^2 := by exact_mod_cast hl
  have h₂ : (upper a:ℝ)*(2^c.s)^2 ≤ (1000:ℝ)*(lastCut c.start c.cuts:ℝ)^2 := by
    exact_mod_cast hu
  have hy₁ : (c.start:ℝ)/2^c.s ≤ y :=
    (div_le_iff₀ hm).mpr (le_of_sq_le_sq (by
      rw [mul_pow]
      linarith only [h₁, mul_le_mul_of_nonneg_right hc.1 (sq_nonneg ((2:ℝ)^c.s))]) (mul_pos hy hm).le)
  have hy₂ : y ≤ (lastCut c.start c.cuts:ℝ)/2^c.s :=
    (le_div_iff₀ hm).mpr (le_of_sq_le_sq (by
      rw [mul_pow]
      linarith only [h₂, mul_le_mul_of_nonneg_right hc.2 (sq_nonneg ((2:ℝ)^c.s))]) (Nat.cast_nonneg _))
  have hpos := (checkPoly_sound _ _ _ _ hp y
    (by simpa only [Cert.par,Nat.cast_zero,sub_zero] using hy₁)
    (by simpa only [Cert.par,Nat.cast_zero,sub_zero] using hy₂)).1
  have heq := same_sound he y
  rw [R.val_mul,R.val_nat,via_val,x_val] at heq
  exact nonneg_of_mul_nonneg_right (hpos.trans_eq heq.symm)
    (Nat.cast_pos.mpr (show 0 < c.den from hd))

theorem radial {r : Index} {a : Bool} (c : Fin 3 → Cert)
    (h : ∀ k, (c k).valid a (residual r a k) = true) : RadialCheck r a :=
  fun y hy ht =>
    ⟨sub_nonneg.mp (((c 0).sound (h 0) hy ht).trans_eq (residual₀ r a y)),
      sub_nonneg.mp (((c 1).sound (h 1) hy ht).trans_eq (residual₁ r a y)),
      sub_nonneg.mp (((c 2).sound (h 2) hy ht).trans_eq (residual₂ r a y))⟩

end Uni

end Thomson18.Histogram

