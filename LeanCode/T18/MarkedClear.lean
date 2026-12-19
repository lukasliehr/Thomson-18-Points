import T18.MarkedOrdinaryLeaf
import T18.MarkedLeaf

/-! Clear the three cubed chord denominators before computing polynomial
enclosures. The only remaining divisions are by fixed constants and the
fixed difference of the two band knots. -/
namespace Thomson18.Marked
open scoped RealInnerProductSpace
open Finset
noncomputable section

namespace Poly

def dot (x : ℝ) := 1-x^2/2

def denom (x y z : ℝ) := (x*y*z)^3

def rooted (r : Fin 19) (S u v w a b : ℝ) :=
  S * (∑ k, kernels r k u v w) +
    (F r u * (b * (w - u*v)) + F r v * (a * (w-v*u)))/2

def radial (r : Fin 19) (S x u a : ℝ) :=
  (x^2*a - 2*S*legVal r u - 2*rooted r S u u 1 a a)/16

def ordinary (r : Fin 19) (x y z : ℝ) :=
  let S := denom x y z
  let u := dot x
  let v := dot y
  let w := dot z
  let a := (y*z)^3
  let b := (x*z)^3
  let c := (x*y)^3
  radial r S x u a + radial r S y v b + radial r S z w c -
    2*(rooted r S u v w a b + rooted r S u w v a c + rooted r S v w u b c) -
    S*(b₀ r + τ r + (18*legVal r 1)/816)

theorem dot_chord {x : ℝ} (hx : 0 < x) : chord (dot x) = x⁻¹ := by
  rw [chord, dot, show 2-2*(1-x^2/2) = x^2 from by ring, Real.sqrt_sq hx.le]

theorem scale_cube {x S a : ℝ} (hx : 0 < x) (he : S = x^3*a) :
    S * chord (dot x)^3 = a := by
  rw [dot_chord hx,he]
  field_simp

theorem rooted_eq (r : Fin 19) {S u v a b : ℝ} (w : ℝ)
    (ha : S * chord u ^ 3 = a) (hb : S * chord v ^ 3 = b) :
    rooted r S u v w a b = S * root r u v w := by
  rw [← ha,← hb,rooted,root]
  ring

theorem radial_eq (r : Fin 19) {S x a : ℝ} (hx : 0 < x) (he : S = x^3*a) :
    radial r S x (dot x) a = S * pairVal r (dot x) :=
  let ha := scale_cube hx he
  let hc : x^2*a = S * chord (dot x) := by rw [he,dot_chord hx]; field_simp
  by
    rw [radial, rooted_eq r 1 ha ha, pairVal, hc]
    ring

theorem ordinary_eq (r : Fin 19) {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    ordinary r x y z = denom x y z * L r (dot x) (dot y) (dot z) :=
  let he : denom x y z = x^3*(y*z)^3 := by unfold denom; ring
  let hf : denom x y z = y^3*(x*z)^3 := by unfold denom; ring
  let hg : denom x y z = z^3*(x*y)^3 := by unfold denom; ring
  let ha := scale_cube hx he
  let hb := scale_cube hy hf
  let hc := scale_cube hz hg
  by
    simp only [ordinary, radial_eq r hx he, radial_eq r hy hf, radial_eq r hz hg,
      rooted_eq r _ ha hb, rooted_eq r _ ha hc, rooted_eq r _ hb hc,L]
    ring

theorem power_eq (r : Fin 19) {x y z : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) :
    Plain.cleared r x y z = 2^52 * ordinary r (Plain.radius x) (Plain.radius y) (Plain.radius z) := by
  rw [ordinary_eq r (Plain.radius_pos hx) (Plain.radius_pos hy) (Plain.radius_pos hz),
    Plain.cleared, mul_assoc]
  rfl

def P (r : Fin 19) (x y z c : ℝ) :=
  let t := dot x
  let u := dot y
  let v := dot z
  let d := endpoint r
  let S := denom x y z
  let D := det u v t
  ordinary r x y z + S * (816 * τ r)/16 +
  ((d.opening:ℝ)/2^52) *
    ((x*z)^3*(v-t*u)+(x*y)^3*(u-t*v)+(1+t)*x^2*(y*z)^3/16) +
  S*((d.charge:ℝ)/2^52)*(c - (d.common:ℝ)/16) -
  2*S*(∑ k, ReTerm r t u v D k) - 2*S*(∑ k, ReTerm r t v u D k) - S*mutualCost r t

def Q (r : Fin 19) (x y z : ℝ) :=
  let t := dot x
  let u := dot y
  let v := dot z
  let S := denom x y z
  let D := det u v t
  ((endpoint r).normal:ℝ)/2^52 * d₀ r * ((x*z)^3 + (x*y)^3) -
    2*S*(∑ k, ImTerm r t u v D k) - 2*S*(∑ k, ImTerm r t v u D k)

theorem P_eq (r : Fin 19) {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (c : ℝ) :
    P r x y z c = denom x y z * Ppart r (dot x) (dot y) (dot z) c :=
  let he : denom x y z = x^3*(y*z)^3 := by unfold denom; ring
  let hf : denom x y z = y^3*(x*z)^3 := by unfold denom; ring
  let hg : denom x y z = z^3*(x*y)^3 := by unfold denom; ring
  let ht : x^2*(y*z)^3 = denom x y z * chord (dot x) := by rw [he,dot_chord hx]; field_simp
  by
    simp only [P, Ppart,offset,ordinary_eq r hx hy hz]
    rw [← scale_cube hy hf,← scale_cube hz hg,mul_assoc (1+dot x) _ ((y*z)^3),ht]
    ring

theorem Q_eq (r : Fin 19) {x y z : ℝ} (hy : 0 < y) (hz : 0 < z) :
    Q r x y z = denom x y z * Qpart r (dot x) (dot y) (dot z) :=
  let hf : denom x y z = y^3*(x*z)^3 := by unfold denom; ring
  let hg : denom x y z = z^3*(x*y)^3 := by unfold denom; ring
  by
    simp only [Q,Qpart]
    rw [← scale_cube hy hf,← scale_cube hz hg]
    ring

end Poly
end
end Thomson18.Marked

