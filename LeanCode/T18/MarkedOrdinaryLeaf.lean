import T18.MarkedOrdered

/-! Ordinary polynomial leaf bounds, including paid coefficient flooring and
the saving for nonnegative terms with all three exponents even. -/
namespace Thomson18.Marked
open scoped RealInnerProductSpace
open Finset
noncomputable section

namespace Plain

def radius (x : ℝ) := (543+257*x)/400
def prod (x : ℝ) := 1 - (radius x)^2/2
def coord (u : ℝ) := (400*Real.sqrt (2-2*u)-543)/257

theorem radius_coord (u : ℝ) : radius (coord u) = Real.sqrt (2-2*u) := by
  unfold radius coord
  ring

theorem radius_pos {x : ℝ} (hx : |x| ≤ 1) : 0 < radius x := by
  unfold radius
  linarith only [(abs_le.mp hx).1]

theorem coord_valid {u : ℝ} (hu : Interval u) : |coord u| ≤ 1 :=
  let h₀ : 0 ≤ 2-2*u := by linarith only [hu.2]
  let h₁ : 286/400 ≤ Real.sqrt (2-2*u) :=
    Real.le_sqrt_of_sq_le (by linarith only [hu.2])
  let h₂ : Real.sqrt (2-2*u) ≤ 2 :=
    (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp (by rw [Real.sq_sqrt h₀]; linarith only [hu.1])
  by unfold coord; exact abs_le.mpr ⟨by linarith only [h₁],by linarith only [h₂]⟩

theorem prod_coord {u : ℝ} (hu : Interval u) : prod (coord u) = u := by
  rw [prod,radius_coord,Real.sq_sqrt (show 0 ≤ 2-2*u by linarith only [hu.2])]
  ring

theorem coord_anti {u v : ℝ} (h : v ≤ u) : coord u ≤ coord v :=
  let he := Real.sqrt_le_sqrt (show 2-2*u ≤ 2-2*v by linarith)
  by unfold coord; linarith only [he]

def cleared (r : Fin 19) (x y z : ℝ) :=
  2^52 * (radius x * radius y * radius z)^3 * L r (prod x) (prod y) (prod z)

def PowerTest : Prop :=
  ∀ r x y z, |x| ≤ 1 → |y| ≤ 1 → |z| ≤ 1 → x ≤ y → y ≤ z →
    prod x ≤ 744/1000 → 0 ≤ det (prod x) (prod y) (prod z) →
      0 ≤ cleared r x y z

theorem sorted_of_power (h : PowerTest) : SortedTest :=
  fun r u v w hu hv hw hd huv hvw =>
    let x := coord u
    let y := coord v
    let z := coord w
    let hx := coord_valid hu
    let hy := coord_valid hv
    let hz := coord_valid hw
    let hc := h r x y z hx hy hz (coord_anti huv) (coord_anti hvw)
      ((prod_coord hu).trans_le hu.2)
      (by simpa only [x,y,z,prod_coord hu,prod_coord hv,prod_coord hw] using hd)
    let hp : 0 < (2:ℝ)^52 * (radius x * radius y * radius z)^3 :=
      mul_pos (by positivity)
        (pow_pos (mul_pos (mul_pos (radius_pos hx) (radius_pos hy)) (radius_pos hz)) _)
    let hn : 0 ≤ L r (prod x) (prod y) (prod z) := nonneg_of_mul_nonneg_right hc hp
    by simpa only [x,y,z,prod_coord hu,prod_coord hv,prod_coord hw] using hn

structure Key where
  i : ℕ
  j : ℕ
  k : ℕ

def Key.value (e : Key) (x y z : ℝ) := x^e.i * y^e.j * z^e.k

def Key.lower (e : Key) (m : ℤ) : ℤ :=
  if e.i = 0 ∧ e.j = 0 ∧ e.k = 0 then m
  else if Even e.i ∧ Even e.j ∧ Even e.k ∧ 0 ≤ m then 0
  else -|m|

theorem Key.abs_le (e : Key) {x y z : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) :
    |e.value x y z| ≤ 1 :=
  let h₁ := pow_le_one₀ (abs_nonneg x) hx (n := e.i)
  let h₂ := pow_le_one₀ (abs_nonneg y) hy (n := e.j)
  let h₃ := pow_le_one₀ (abs_nonneg z) hz (n := e.k)
  by simpa only [value,abs_mul,abs_pow] using
    mul_le_one₀ (mul_le_one₀ h₁ (by positivity) h₂) (by positivity) h₃

theorem Key.cost (e : Key) {x y z : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1)
    (m : ℤ) : (e.lower m:ℝ) ≤ (m:ℝ) * e.value x y z :=
  if h : e.i = 0 ∧ e.j = 0 ∧ e.k = 0 then by simp [lower,h,value]
  else if ht : Even e.i ∧ Even e.j ∧ Even e.k ∧ 0 ≤ m then
    let hp : 0 ≤ e.value x y z :=
      mul_nonneg (mul_nonneg (ht.1.pow_nonneg _) (ht.2.1.pow_nonneg _)) (ht.2.2.1.pow_nonneg _)
    by simpa only [lower,if_neg h,if_pos ht,Int.cast_zero] using
      mul_nonneg (show (0:ℝ) ≤ m by exact_mod_cast ht.2.2.2) hp
  else
    let hb := mul_le_mul_of_nonneg_left (e.abs_le hx hy hz) (abs_nonneg (m:ℝ))
    let hm := _root_.abs_le.mp ((abs_mul (m:ℝ) (e.value x y z)).trans_le
      (hb.trans_eq (mul_one _)))
    by simpa only [lower,if_neg h,if_neg ht,Int.cast_neg,Int.cast_abs] using hm.1

theorem Key.paid (e : Key) {x y z : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1)
    {m : ℤ} {c : ℝ} (hc : |c - (m:ℝ)| ≤ 1) :
    (e.lower m:ℝ) - 1 ≤ c * e.value x y z :=
  let ha : |(c-(m:ℝ))*e.value x y z| ≤ 1 :=
    (abs_mul _ _).trans_le (mul_le_one₀ hc (abs_nonneg _) (e.abs_le hx hy hz))
  by linarith only [(_root_.abs_le.mp ha).1, e.cost hx hy hz m]

theorem paid_leaf {ι : Type} [Fintype ι] {x y z : ℝ}
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1)
    (e : ι → Key) (m : ι → ℤ) (c : ι → ℝ) (offset : ℝ)
    (he : ∀ i, |c i - (m i:ℝ)| ≤ 1)
    (ht : 0 ≤ offset + ∑ i, (((e i).lower (m i) : ℝ)-1)) :
    0 ≤ offset + ∑ i, c i * (e i).value x y z :=
  ht.trans (add_le_add le_rfl (sum_le_sum fun i _ => (e i).paid hx hy hz (he i)))

end Plain
end
end Thomson18.Marked

