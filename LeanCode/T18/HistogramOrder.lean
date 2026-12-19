import T18.HistogramMixedCore

/-! A dyadic interval travels with each pair of homogeneous weights.
The identity x = l*u + h*v remains valid when either child is reversed.
The denominator times (u+v) is always one. -/
noncomputable section
namespace Thomson18.Histogram.Order
open CAP.Bernstein Crossing Crossing.Bern

structure Axis where
  lo : ℕ
  hi : ℕ
  den : ℕ

def Axis.next (A : Axis) (side : ℕ) : Axis :=
  ⟨A.lo+A.hi, if side = 0 then 2*A.hi else 2*A.lo, 2*A.den⟩

def Axis.value (A : Axis) (p q : ℝ) := A.lo * p + A.hi * q
def Axis.valid (A : Axis) (p q : ℝ) := A.den * (p+q) = 1

theorem high (A : Axis) {p q : ℝ} (h : A.valid p q) :
    (A.next 0).valid p ((q-p)/2) ∧
    (A.next 0).value p ((q-p)/2) = A.value p q := by
  simp only [Axis.next, Axis.valid, Axis.value, eq_self, ite_true, Nat.cast_add,
    Nat.cast_mul, Nat.cast_ofNat] at *
  exact ⟨by linarith only [h], by ring⟩

theorem low (A : Axis) {p q : ℝ} (h : A.valid p q) :
    (A.next 1).valid q ((p-q)/2) ∧
    (A.next 1).value q ((p-q)/2) = A.value p q := by
  norm_num [Axis.next, Axis.valid, Axis.value] at *
  exact ⟨by linarith only [h], by ring⟩

theorem lower {A : Axis} {p q : ℝ} (h : A.valid p q) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (min A.lo A.hi : ℕ) ≤ A.value p q * (A.den:ℝ) :=
  have hv : ((min A.lo A.hi:ℕ):ℝ) * (p+q) ≤ A.value p q := by
    rw [mul_add,Axis.value]
    exact add_le_add
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_left _ _)) hp)
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_right _ _)) hq)
  have he : (p+q) * (A.den:ℝ) = 1 := (mul_comm _ _).trans h
  by simpa only [mul_assoc,he,mul_one] using
    mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg (α:=ℝ) A.den)

theorem upper {A : Axis} {p q : ℝ} (h : A.valid p q) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    A.value p q * (A.den:ℝ) ≤ (max A.lo A.hi : ℕ) :=
  have hv : A.value p q ≤ ((max A.lo A.hi:ℕ):ℝ) * (p+q) := by
    rw [mul_add,Axis.value]
    exact add_le_add
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_max_left _ _)) hp)
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_max_right _ _)) hq)
  have he : (p+q) * (A.den:ℝ) = 1 := (mul_comm _ _).trans h
  by simpa only [mul_assoc,he,mul_one] using
    mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg (α:=ℝ) A.den)

def beyond (A B : Axis) :=
  Nat.blt (max B.lo B.hi * A.den) (min A.lo A.hi * B.den)

theorem incompatible {A B : Axis} {p q r s : ℝ}
    (hA : A.valid p q) (hB : B.valid r s)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hle : A.value p q ≤ B.value r s) (h : beyond A B = true) : False :=
  have gt : ((max B.lo B.hi:ℕ):ℝ) * A.den < ((min A.lo A.hi:ℕ):ℝ) * B.den := by
    exact_mod_cast (show max B.lo B.hi * A.den < min A.lo A.hi * B.den from Nat.blt_eq.mp h)
  have h₁ := mul_le_mul_of_nonneg_right (lower hA hp hq) (Nat.cast_nonneg (α:=ℝ) B.den)
  have h₂ := mul_le_mul_of_nonneg_right (upper hB hr hs) (Nat.cast_nonneg (α:=ℝ) A.den)
  have h₃ := mul_le_mul_of_nonneg_right hle
    (mul_nonneg (Nat.cast_nonneg (α:=ℝ) A.den) (Nat.cast_nonneg (α:=ℝ) B.den))
  by linarith only [gt,h₁,h₂,h₃]

abbrev Box := ℕ → Axis
def unit : Box := fun _ => ⟨0,1,1⟩
def next (B : Box) (a side : ℕ) : Box := fun i =>
  if i = min a 2 then (B i).next side else B i

def sorted (j : ℕ) (x : ℕ → ℝ) : Prop :=
  (j ≠ 2 → x 0 ≤ x 1) ∧ (j ≠ 1 → x 1 ≤ x 2)

def represents (B : Box) (u v x : ℕ → ℝ) : Prop :=
  ∀ i, (B i).valid (u i) (v i) ∧ (B i).value (u i) (v i) = x i

theorem root (x : ℕ → ℝ) : represents unit (fun i => 1-x i) x x :=
  fun i => by simp [unit,Axis.valid,Axis.value]

theorem right {B : Box} {u v x : ℕ → ℝ} (h : represents B u v x) (a : ℕ) :
    represents (next B a 0) u
      (updR v (min a 2) ((v (min a 2)-u (min a 2))/2)) x :=
  fun i => if hi : i = min a 2 then
    let he := high _ (h i).1
    by simpa only [next,hi,if_true,updR_self] using And.intro he.1 (he.2.trans (h i).2)
  else by simpa only [next,if_neg hi,updR_ne _ _ _ _ hi] using h i

theorem left {B : Box} {u v x : ℕ → ℝ} (h : represents B u v x) (a : ℕ) :
    represents (next B a 1) (updR u (min a 2) (v (min a 2)))
      (updR v (min a 2) ((u (min a 2)-v (min a 2))/2)) x :=
  fun i => if hi : i = min a 2 then
    let he := low _ (h i).1
    by simpa only [next,hi,if_true,updR_self] using And.intro he.1 (he.2.trans (h i).2)
  else by simpa only [next,if_neg hi,updR_ne _ _ _ _ hi] using h i

end Thomson18.Histogram.Order

