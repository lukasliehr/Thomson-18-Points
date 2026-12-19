import T18.GraphBoundsMarkedNonFast
import T18.GraphBoundsMarkedFrozen

/-! Separate the Gram sums, which depend only on an endpoint, from the
terms that use the low or high patch for the last product. Both orientations
and both adjacent anchor intervals reuse each expensive integer. -/
noncomputable section
namespace Thomson18.Marked.Special.Exterior.Weight
open Crossing Crossing.Separation.Poly Box12 Box12.Code CAP CAP.Bernstein Frozen
set_option maxHeartbeats 1200000
set_option maxRecDepth 25000

def realCore (D : Endpoint) (p : Trial) :=
  let x := R.onevar 0
  let y := R.onevar 1
  let z := R.onevar 2
  Swap.outer D + R.divide (R.nat 816 * dyad D.tau) 16 +
    dyad D.charge * (R.nat 1-R.divide (R.nat D.common) 16) -
    R.nat 2*extRe D x y z - R.nat 2*extRe D x z y - p.cost.poly x - dyad D.charge

def term (D : Endpoint) (p : Trial) (alt : Bool) :=
  let x := R.onevar 0
  let y := R.onevar 1
  let z := R.onevar 2
  let c := p.endp alt
  Cache.correction D p.a p.b c +
    dyad D.opening * (tab p.b y*(z-x*y)+tab c z*(y-x*z)+
      tab p.a x*R.divide (R.nat 1-x^2) 8) -
    R.divide (p.a.eps+p.b.eps+c.eps) 16

def realSide (D : Endpoint) (p : Trial) (alt : Bool) :=
  realCore D p + term D p alt

def imCore (D : Endpoint) :=
  let x := R.onevar 0
  let y := R.onevar 1
  let z := R.onevar 2
  R.nat 2*extIm D x y z + R.nat 2*extIm D x z y

def imSide (D : Endpoint) (p : Trial) (alt s : Bool) :=
  let y := R.onevar 1
  let z := R.onevar 2
  let c := p.endp alt
  signed s (dyad D.normal * d D * (tab p.b y+tab c z) -
    imCore D) - R.divide (p.b.eps+c.eps) 16

def left (i j : Fin 19) (p q : Trial) (alt : Bool) :=
  combine i j (realSide (endpoint i) p alt) (realSide (endpoint j) q alt)

def full (i j : Fin 19) (p q : Trial) (alt s : Bool) :=
  let δ := determinant (R.onevar 0) (R.onevar 1) (R.onevar 2)
  let u := R.nat (k i)*δ+R.nat (m i)
  let a := R.nat 2*R.nat (l i)*u
  let b := u^2 + R.nat (l i)^2*δ
  a * left i j p q alt + b * combine i j (imSide (endpoint i) p alt s)
    (imSide (endpoint j) q alt s)

theorem real_eq (i : Fin 19) (p : Trial) (alt : Bool) (x y z : ℝ) :
    (realSide (endpoint i) p alt).val x y z = (firstCode (endpoint i) p alt).val x y z := by
  rw [← changed_eq]
  simp only [realSide,realCore,term,changed,R.val_add,R.val_sub]
  ring

theorem im_eq (i : Fin 19) (p : Trial) (alt s : Bool) (x y z : ℝ) :
    (imSide (endpoint i) p alt s).val x y z = (secondCode (endpoint i) p alt s).val x y z := by
  have rebracket (a b c : ℝ) : a - (b + c) = a - b - c := by ring
  simp only [imSide,imCore,secondCode,signed_val,R.val_add,R.val_sub,rebracket]

theorem left_eq (i j : Fin 19) (p q : Trial) (alt : Bool) (x y z : ℝ) :
    (left i j p q alt).val x y z = (poly i j p q alt).val x y z := by
  simp only [left,poly,combine_val,real_eq]

theorem full_eq (i j : Fin 19) (p q : Trial) (alt s : Bool) (x y z : ℝ) :
    (full i j p q alt s).val x y z = (both i j p q alt s).val x y z := by
  simp only [full,both,R.val_add,R.val_mul,left_eq,combine_val,im_eq]

theorem num_neg (P : Params) (a : R) : num P (-a) = -num P a := by
  change Fast.ev (kpt P.V (Nat.succ P.n)) (.neg a.num) = _
  rw [Fast.ev]
  rfl

theorem num_sub (P : Params) (a b : R) :
    num P (a-b) = ((stretch a.den b.den:ℕ):ℤ)*num P a +
      ((stretch b.den a.den:ℕ):ℤ)*(-num P b) := by
  change num P (a + -b) = _
  rw [num_add,num_neg]
  rfl

theorem num_signed (P : Params) (s : Bool) (a : R) :
    num P (signed s a) = if s then num P a else -num P a := by
  cases s
  · exact num_neg P a
  · rfl

def pointTest (i j : Fin 19) (alt : Bool) (n : ℕ) (a c : R) (g : Bern.Cut) :=
  let K := box i j alt n
  let b := reject a
  let u := (bias K:ℤ) + num K c
  let t := Expr.lit 1 * a.num
  (Nat.beq a.den c.den && Nat.ble 1 K.V && degOK (Nat.succ K.n) t &&
    bitsOK K 1 t && decide (0 ≤ u) && dataOk K u.toNat) &&
    Fast.fit K b && Bern.check K u.toNat (Fast.packed K b) g

theorem sound {i j : Fin 19} {alt : Bool} {n : ℕ} {a c : R} {g : Bern.Cut}
    (he : ∀ x y z, c.val x y z = a.val x y z) (h : pointTest i j alt n a c g = true) :
    Exterior.test i j alt n a g = true := efficient_sound he h

#print axioms sound
end Thomson18.Marked.Special.Exterior.Weight
