import T18.GraphBoundsMarkedScope

/-! Evaluate the signed Kronecker substitution on a single integer.
The original checker uses two natural numbers and four products per
multiplication. The identity below recovers exactly that Boolean test. -/
namespace Thomson18.Marked.Special.Fast
open CAP CAP.Bernstein Crossing Crossing.Separation.Poly
noncomputable section

set_option maxHeartbeats 800000

def ev (g : Fin 3 → ℕ) : Expr → ℤ
  | .lit n => n
  | .var i => g i
  | .neg a => -(ev g a)
  | .plus a b => ev g a + ev g b
  | .times a b => ev g a * ev g b

theorem ev_eq (g : Fin 3 → ℕ) (x : Expr) :
    ev g x = ((x.unsigned g).1:ℤ) - (x.unsigned g).2 := by
  induction x <;> simp [ev,Expr.unsigned, *] <;> ring

def val (P : Params) (a : R) :=
  (bias P:ℤ) + ev (kpt P.V (Nat.succ P.n)) a.num

def packed (P : Params) (a : R) := (val P a).toNat

theorem cast_val (P : Params) (a : R) :
    val P a = (bias P:ℤ) +
      (((a.num.unsigned (kpt P.V (Nat.succ P.n))).1:ℤ) -
      (a.num.unsigned (kpt P.V (Nat.succ P.n))).2) := by
  rw [val,ev_eq]

theorem payload_eq (P : Params) (a : R) : payload P a = packed P a := by
  rw [packed,cast_val]
  simp only [payload,Nat.add_eq,Nat.sub_eq]
  omega

def fit (P : Params) (a : R) :=
  let t := Expr.lit 1 * a.num
  Nat.ble 1 P.V && degOK (Nat.succ P.n) t && bitsOK P 1 t &&
    decide (0 ≤ val P a) && dataOk P (packed P a)

theorem word (P : Params) (a : R) (h : 0 ≤ val P a) :
    wordOK P (packed P a) 1 (Expr.lit 1 * a.num) = true := by
  have hl : ((packed P a):ℤ) = val P a := Int.toNat_of_nonneg h
  rw [cast_val] at hl
  change wordOK P (packed P a) 1 (.times (.lit 1) a.num) = true
  simp only [wordOK,Expr.unsigned,Nat.cast_one,Nat.mul_eq,Nat.add_eq,Nat.beq_eq,
    one_mul,zero_mul,add_zero]
  omega

theorem fit_sound {P : Params} {a : R} (h : fit P a = true) :
    a.agreesR P (packed P a) a.den = true := by
  simp only [fit,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hv,hd⟩,hb⟩,hn⟩,hx⟩ := h
  have hs : stretch a.den a.den = 1 := by
    unfold stretch
    rw [Nat.gcd_self]
    exact Nat.div_self a.pos
  rw [R.agreesR,hs,Separation.Poly.check,hv,hx,hd,hb,word P a hn]
  rfl

def test (i j : Fin 19) (n : ℕ) (a : R) (g : CAP.Bernstein.Tree) :=
  let P := paramsC i j n
  fit P a && CAP.Bernstein.check P (packed P a) g

theorem test_sound {i j : Fin 19} {n : ℕ} {a : R} {g : CAP.Bernstein.Tree}
    (h : test i j n a g = true) : checked i j n a g = true := by
  simp only [test,Bool.and_eq_true] at h
  simp only [checked,payload_eq,fit_sound h.1,h.2,Bool.and_self]

#print axioms payload_eq
#print axioms test_sound
end
end Thomson18.Marked.Special.Fast
