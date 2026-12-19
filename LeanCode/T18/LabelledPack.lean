import T18.LabelledAux
import CAP.Wsos.Cheb
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Rational polynomial expressions with a Kronecker evaluation witness, ported from the
17-point module `InnerPack`.  The meaning of an expression is the real polynomial itself,
so a passed zero test is an identity of polynomials.  No theorem trusts the conversion of
real coefficients to integers. -/
noncomputable section
namespace Thomson18.Labelled.K
open CAP.Wsos
open MvPolynomial

abbrev RP := MvPolynomial (Fin 3) ℝ

def up : CAP.Wsos.Poly →+* RP := MvPolynomial.map (Int.castRingHom ℝ)

theorem up_C (n : ℤ) : up (C n) = C (n:ℝ) := by simp [up]
theorem up_X (i : Fin 3) : up (X i) = X i := by simp [up]

structure E (P : Params) where
  pos : ℕ
  neg : ℕ
  den : ℕ
  mass : ℕ
  degree : ℕ
  F : CAP.Wsos.Poly
  dpos : 0 < den
  exact_eval : (pos:ℤ) - (neg:ℤ) = ev P F
  bound : Bd F mass degree

variable {P : Params}

def E.poly (a : E P) : RP := C ((a.den:ℝ)⁻¹) * up a.F

def nat (n : ℕ) : E P where
  pos := n
  neg := 0
  den := 1
  mass := n
  degree := 0
  F := C (n:ℤ)
  dpos := Nat.one_pos
  exact_eval := by simp [ev]
  bound := Bd.natCast n

def X0 : E P where
  pos := 1 <<< P.W
  neg := 0
  den := 1
  mass := 1
  degree := 1
  F := X 0
  dpos := Nat.one_pos
  exact_eval := by simp [ev_X0, Nat.one_shiftLeft]
  bound := Bd.X 0

def X1 : E P where
  pos := 1 <<< (P.W*P.k1)
  neg := 0
  den := 1
  mass := 1
  degree := 1
  F := X 1
  dpos := Nat.one_pos
  exact_eval := by simp [ev_X1, Nat.one_shiftLeft]
  bound := Bd.X 1

def X2 : E P where
  pos := 1 <<< (P.W*P.k2)
  neg := 0
  den := 1
  mass := 1
  degree := 1
  F := X 2
  dpos := Nat.one_pos
  exact_eval := by simp [ev_X2, Nat.one_shiftLeft]
  bound := Bd.X 2

def times (a b : E P) : E P where
  pos := Nat.add (Nat.mul a.pos b.pos) (Nat.mul a.neg b.neg)
  neg := Nat.add (Nat.mul a.pos b.neg) (Nat.mul a.neg b.pos)
  den := Nat.mul a.den b.den
  mass := Nat.mul a.mass b.mass
  degree := Nat.add a.degree b.degree
  F := a.F * b.F
  dpos := Nat.mul_pos a.dpos b.dpos
  exact_eval := by
    rw [map_mul, ← a.exact_eval, ← b.exact_eval]
    change ((a.pos * b.pos + a.neg * b.neg : ℕ) : ℤ) -
      ((a.pos * b.neg + a.neg * b.pos : ℕ) : ℤ) = _
    simp only [Nat.cast_add, Nat.cast_mul]
    ring
  bound := a.bound.mul b.bound

def stretch (a b : ℕ) := Nat.div b (Nat.gcd a b)

theorem stretch_pos (a b : ℕ) (hb : 0 < b) : 0 < stretch a b :=
  Nat.div_pos (Nat.le_of_dvd hb (Nat.gcd_dvd_right a b)) (Nat.gcd_pos_of_pos_right a hb)

theorem stretch_eq (a b : ℕ) : a * stretch a b = b * stretch b a := by
  change a * (b / Nat.gcd a b) = b * (a / Nat.gcd b a)
  rw [← Nat.mul_div_assoc a (Nat.gcd_dvd_right a b), ← Nat.mul_div_assoc b (Nat.gcd_dvd_right b a),
    mul_comm a b, Nat.gcd_comm a b]

def plus (a b : E P) : E P where
  pos := Nat.add (Nat.mul (stretch a.den b.den) a.pos) (Nat.mul (stretch b.den a.den) b.pos)
  neg := Nat.add (Nat.mul (stretch a.den b.den) a.neg) (Nat.mul (stretch b.den a.den) b.neg)
  den := Nat.mul a.den (stretch a.den b.den)
  mass := Nat.add (Nat.mul (stretch a.den b.den) a.mass) (Nat.mul (stretch b.den a.den) b.mass)
  degree := max a.degree b.degree
  F := C (stretch a.den b.den : ℤ)*a.F + C (stretch b.den a.den : ℤ)*b.F
  dpos := Nat.mul_pos a.dpos (stretch_pos _ _ b.dpos)
  exact_eval := by
    rw [map_add, map_mul, map_mul, ← a.exact_eval, ← b.exact_eval]
    change ((stretch a.den b.den * a.pos + stretch b.den a.den * b.pos : ℕ) : ℤ) -
      ((stretch a.den b.den * a.neg + stretch b.den a.den * b.neg : ℕ) : ℤ) = _
    simp only [Nat.cast_add, Nat.cast_mul, ev, eval_C]
    ring
  bound := ((a.bound.mono le_rfl (le_max_left a.degree b.degree)).smul (stretch a.den b.den)).add
    ((b.bound.mono le_rfl (le_max_right a.degree b.degree)).smul (stretch b.den a.den))

def minus (a : E P) : E P where
  pos := a.neg
  neg := a.pos
  den := a.den
  mass := a.mass
  degree := a.degree
  F := -a.F
  dpos := a.dpos
  exact_eval := by rw [map_neg, ← a.exact_eval, neg_sub]
  bound := a.bound.neg

instance : Add (E P) := ⟨plus⟩
instance : Sub (E P) := ⟨fun a b => plus a (minus b)⟩
instance : Mul (E P) := ⟨times⟩

def divide (a : E P) (n : ℕ) : E P :=
  { a with den := Nat.mul a.den (max 1 n), dpos := Nat.mul_pos a.dpos (Nat.le_max_left 1 n) }

def zeroTest (a : E P) : Bool :=
  Nat.beq a.pos a.neg && Nat.ble a.degree P.D && Nat.blt a.mass ((1 <<< (P.W - 1)))

structure Good (P : Params) : Prop where
  layout : LayoutInj P.D P.k1 P.k2
  first : 1 ≤ P.k1
  order : P.k1 ≤ P.k2
  slots : P.k2 * P.D < P.slots
  width : 1 ≤ P.W

theorem zero_sound {a : E P} (gp : Good P) (ha : zeroTest a = true) : a.poly = 0 := by
  simp only [zeroTest, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.one_shiftLeft] at ha
  have h0 : ev P a.F = 0 := by rw [← a.exact_eval, Nat.eq_of_beq_eq_true ha.1.1, sub_self]
  have he := kron_zero P gp.layout gp.first gp.order gp.slots gp.width
    (a.bound.mono le_rfl ha.1.2) ha.2 (by rw [h0])
  simp [E.poly, he]

@[simp] theorem poly_nat (n : ℕ) : (nat n : E P).poly = C (n:ℝ) := by
  simp [E.poly, nat, up]

@[simp] theorem poly_X0 : (X0 : E P).poly = X 0 := by simp [E.poly, X0, up]
@[simp] theorem poly_X1 : (X1 : E P).poly = X 1 := by simp [E.poly, X1, up]
@[simp] theorem poly_X2 : (X2 : E P).poly = X 2 := by simp [E.poly, X2, up]

@[simp] theorem poly_mul (a b : E P) : (a*b).poly = a.poly * b.poly := by
  change C ((((a.den * b.den : ℕ)) : ℝ)⁻¹) * up (a.F * b.F) = _
  rw [map_mul, Nat.cast_mul, mul_inv, C_mul, E.poly, E.poly]
  ring

theorem poly_divide (a : E P) (n : ℕ) (hn : 0 < n) :
    (divide a n).poly = C ((n:ℝ)⁻¹) * a.poly := by
  change C ((((a.den * max 1 n : ℕ)) : ℝ)⁻¹) * up a.F = _
  rw [max_eq_right hn, Nat.cast_mul, mul_inv, C_mul, E.poly]
  ring

theorem poly_plus (a b : E P) : (plus a b).poly = a.poly + b.poly := by
  change C ((((a.den * stretch a.den b.den : ℕ)) : ℝ)⁻¹) *
    up (C (stretch a.den b.den : ℤ) * a.F + C (stretch b.den a.den : ℤ) * b.F) = _
  have ha : (a.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr a.dpos.ne'
  have hb : (b.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr b.dpos.ne'
  have hs : ((stretch a.den b.den : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (stretch_pos _ _ b.dpos).ne'
  have ht : ((stretch b.den a.den : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (stretch_pos _ _ a.dpos).ne'
  have he : (a.den : ℝ) * (stretch a.den b.den : ℕ) = (b.den : ℝ) * (stretch b.den a.den : ℕ) := by
    exact_mod_cast stretch_eq a.den b.den
  have e1 : (((a.den * stretch a.den b.den : ℕ) : ℝ))⁻¹ * (((stretch a.den b.den : ℕ) : ℤ) : ℝ) =
      (a.den:ℝ)⁻¹ := by
    rw [Int.cast_natCast, Nat.cast_mul]; field_simp
  have e2 : (((a.den * stretch a.den b.den : ℕ) : ℝ))⁻¹ * (((stretch b.den a.den : ℕ) : ℤ) : ℝ) =
      (b.den:ℝ)⁻¹ := by
    rw [Int.cast_natCast, Nat.cast_mul, he]; field_simp
  rw [map_add, map_mul, map_mul, up_C, up_C, E.poly, E.poly, ← e1, ← e2, C_mul, C_mul]
  ring

@[simp] theorem poly_add (a b : E P) : (a + b).poly = a.poly + b.poly := poly_plus a b

theorem poly_minus (a : E P) : (minus a).poly = -a.poly := by simp [E.poly, minus]

@[simp] theorem poly_sub (a b : E P) : (a - b).poly = a.poly - b.poly :=
  (poly_plus a (minus b)).trans (by rw [poly_minus, sub_eq_add_neg])

def sum (n : ℕ) (f : ℕ → E P) : E P :=
  Nat.rec (motive := fun _ => E P) (nat 0) (fun i a => a + f i) n

@[simp] theorem poly_sum (n : ℕ) (f : ℕ → E P) :
    (sum n f).poly = ∑ i : Fin n, (f i).poly := by
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    exact (poly_add (sum n f) (f n)).trans (congrArg (· + _) ih)

def power (u : E P) (n : ℕ) : E P :=
  Nat.rec (motive := fun _ => E P) (nat 1) (fun _ a => a * u) n

@[simp] theorem poly_power (a : E P) (n : ℕ) : (power a n).poly = a.poly ^ n := by
  induction n with
  | zero => simp [power]
  | succ n ih =>
    rw [pow_succ]
    exact (poly_mul (power a n) a).trans (congrArg (· * _) ih)

def dif (u v : ℕ) : E P := nat (u-v) - nat (v-u)

@[simp] theorem poly_dif (u v : ℕ) : (dif u v : E P).poly = C ((u:ℝ) - v) := by
  rw [dif, poly_sub, poly_nat, poly_nat, ← C_sub]
  congr 1
  rcases le_total u v with h | h
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, zero_sub, Nat.cast_sub h, neg_sub]
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, sub_zero, Nat.cast_sub h]

/-- A natural number with the bias `2 ^ 44`, divided by `2 ^ e`. -/
def sg (x : ℕ) : ℝ := (x:ℝ) - 2^44

def scaled (x e : ℕ) : E P := divide (dif x (2^44)) (2^e)

theorem poly_scaled (x e : ℕ) : (scaled x e : E P).poly = C (sg x / 2^e) := by
  rw [scaled, poly_divide _ _ (by positivity), poly_dif, ← C_mul, sg]
  congr 1
  push_cast
  ring

/-- The quotient of a signed number by `4 ^ e`. -/
def quot (p q e : ℕ) : E P := divide (dif p q) (4^e)

theorem poly_quot (p q e : ℕ) :
    (quot p q e : E P).poly = C (((p:ℝ) - q) / (2^e * 2^e)) := by
  rw [quot, poly_divide _ _ (by positivity), poly_dif, ← C_mul]
  congr 1
  have h : (4:ℝ)^e = 2^e * 2^e := by rw [← mul_pow]; norm_num
  push_cast
  rw [h]
  ring

def cheb (x : E P) : ℕ → E P
  | 0 => nat 1
  | 1 => x
  | n+2 => nat 2 * x * cheb x (n+1) - cheb x n

@[simp] theorem poly_cheb (a : E P) : ∀ n, (cheb a n).poly = tV a.poly n
  | 0 => by simp [cheb, tV]
  | 1 => by simp [cheb, tV]
  | n+2 => by
    rw [cheb, tV]
    simp only [poly_sub, poly_mul, poly_nat, Nat.cast_ofNat, map_ofNat, poly_cheb a (n+1),
      poly_cheb a n]

end K

/-! Fast exact dot products of the entries of a dyadic factor (entries below `2 ^ 45`,
at most 1024 of them, slots of 100 bits). -/
namespace Dot
open CAP Finset

def packVec (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i old => Nat.add old (Nat.shiftLeft (f i) (Nat.mul 100 i))) n

theorem packVec_eq (n : ℕ) (f : ℕ → ℕ) : packVec n f = packSum 100 n f := by
  induction n with
  | zero => simp [packVec, packSum]
  | succ n ih =>
    rw [packSum, sum_range_succ]
    exact congrArg₂ (· + ·) ih (Nat.shiftLeft_eq (f n) (100*n))

def dot (n : ℕ) (f g : ℕ → ℕ) : ℕ :=
  slot 100 (packVec n f * packVec n (fun r => g (n-1-r))) (n-1)

def Valid (f : ℕ → ℕ) := ∀ i, f i < 2^45

theorem dot_eq (n : ℕ) (hn : 0 < n) (hm : n ≤ 1024) (f g : ℕ → ℕ) (hf : Valid f) (hg : Valid g) :
    dot n f g = ∑ r : Fin n, f r * g r := by
  have hlt (i j : ℕ) : f i * g (n - 1 - j) < 2^90 :=
    (Nat.mul_lt_mul_of_lt_of_lt (hf i) (hg _)).trans_eq (by decide)
  rw [dot, packVec_eq, packVec_eq, Aux.slot_mul_packSum 100 n f
    (fun i => g (n-1-i)) (2^90) hn (by decide)
    ((Nat.mul_le_mul_right _ hm).trans_eq (by decide)) (fun i j _ _ => hlt i j)]
  rw [← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun r _ => by rw [show n - 1 - (n - 1 - r.val) = r.val by omega]

def seg (nc row o : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight row (Nat.mul (Nat.mul 45 nc) o)) (Nat.sub (Nat.shiftLeft 1 (Nat.mul 45 nc)) 1)

/-- Entry `r` of the vector number `o` of a row; a vector has `nc` entries of 45 bits. -/
def vec (nc row o r : ℕ) : ℕ := slot 45 (seg nc row o) r

theorem valid_vec (nc row o : ℕ) : Valid (vec nc row o) := fun _ => slot_lt 45 _ _

def bias : ℕ := 2^44
def ones : ℕ → ℕ := fun _ => 1
theorem valid_ones : Valid ones := fun _ => (by decide : 1 < 2^45)

def pos (n : ℕ) (f g : ℕ → ℕ) : ℕ := dot n f g + n * bias * bias
def neg (n : ℕ) (f g : ℕ → ℕ) : ℕ := bias * (dot n f ones + dot n ones g)

theorem cast_dot (n : ℕ) (hn : 0 < n) (hm : n ≤ 1024) (f g : ℕ → ℕ) (hf : Valid f) (hg : Valid g) :
    (pos n f g : ℝ) - neg n f g = ∑ r : Fin n, K.sg (f r) * K.sg (g r) := by
  rw [pos, neg, dot_eq n hn hm f g hf hg, dot_eq n hn hm f ones hf valid_ones,
    dot_eq n hn hm ones g valid_ones hg]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sum, ones, mul_one, one_mul, bias, Nat.cast_pow,
    Nat.cast_ofNat, K.sg]
  simp only [mul_sub, sub_mul, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end Dot
end Thomson18.Labelled
