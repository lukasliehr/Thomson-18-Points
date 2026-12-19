import T18.GraphBoundsMarkedSwap
import T18.GraphBoundsMarkedMeasure

/-! Materialize intermediate coefficient numerals between kernel checks.
The packing and range checks remain identical to the original ones. -/
noncomputable section
namespace Thomson18.Marked.Special.Frozen
open CAP CAP.Bernstein Crossing Crossing.Separation.Poly

def num (P : Params) (a : R) := Fast.ev (kpt P.V (Nat.succ P.n)) a.num

theorem num_add (P : Params) (a b : R) :
    num P (a+b) = ((stretch a.den b.den:ℕ):ℤ)*num P a +
      ((stretch b.den a.den:ℕ):ℤ)*num P b := by
  change Fast.ev (kpt P.V (Nat.succ P.n)) (.plus (.times (.lit (stretch a.den b.den)) a.num) (.times (.lit (stretch b.den a.den)) b.num)) = _
  simp only [Fast.ev,num]

theorem num_mul (P : Params) (a b : R) :
    num P (a*b) = num P a * num P b := by
  change Fast.ev (kpt P.V (Nat.succ P.n)) (.times a.num b.num) = _
  rw [Fast.ev]
  rfl

def test (i j : Fin 19) (n : ℕ) (a b : R) (g : CAP.Bernstein.Tree) :=
  let K := paramsC i j n
  let u := (bias K:ℤ) + num K b
  let t := Expr.lit 1 * a.num
  (Nat.beq a.den b.den && Nat.ble 1 K.V && degOK (Nat.succ K.n) t &&
    bitsOK K 1 t && decide (0 ≤ u) && dataOk K u.toNat) &&
  CAP.Bernstein.check K u.toNat g

theorem sound {i j : Fin 19} {n : ℕ} {a b : R} {g : CAP.Bernstein.Tree}
    (he : ∀ x y z, b.val x y z = a.val x y z) (h : test i j n a b g = true) :
    checked i j n a g = true := Swap.test_sound he h

#print axioms sound
end Thomson18.Marked.Special.Frozen
