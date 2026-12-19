import T18.LabelledPack
import T18.LabelledWitness
import CAP.Wsos.Weights

/-! Masked integer sums of squares with their explicit columns, the Chebyshev remainder
as a `Remainder`, and the operations on witnesses (port of the 17-point `InnerSquares`,
for any Kronecker layout). -/
noncomputable section
namespace Thomson18.Labelled.K
open CAP.Wsos MvPolynomial

variable {P : Params}

def circ (u v t : E P) : ℕ → E P
  | 0 => nat 1
  | 1 => t - u*v
  | n+2 => nat 2 * (t-u*v) * circ u v t (n+1) - (nat 1-u*u) * (nat 1-v*v) * circ u v t n

theorem poly_circ (u v t : E P) : ∀ m, (circ u v t m).poly = circle u.poly v.poly t.poly m
  | 0 => by simp [circ, circle]
  | 1 => by simp [circ, circle]
  | n+2 => by
    rw [circ, circle]
    simp only [poly_sub, poly_mul, poly_nat, Nat.cast_ofNat, Nat.cast_one, map_ofNat, map_one,
      poly_circ u v t (n+1), poly_circ u v t n, pow_two]

def legE (t : E P) : ℕ → E P
  | 0 => nat 1
  | 1 => t
  | n+2 => divide (nat (2*n+3) * t * legE t (n+1) - nat (n+1) * legE t n) (n+2)

theorem poly_leg (t : E P) : ∀ n, (legE t n).poly = legendre t.poly n
  | 0 => by simp [legE, legendre]
  | 1 => by simp [legE, legendre]
  | n+2 => by
    rw [legE, legendre, poly_divide _ _ (by omega : 0 < n + 2)]
    simp only [poly_sub, poly_mul, poly_nat, poly_leg t (n+1), poly_leg t n, Nat.cast_add,
      Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]

/-! ## Sums of squares -/

structure Block where
  rank : ℕ
  col : ℕ → ℕ

def mon (P : Params) (d : ℕ) : ℕ :=
  nth (monoGo P.W (Nat.mul P.W P.k1) (Nat.mul P.W P.k2) (Nat.succ P.d) 1 1 1) d

structure Fit (P : Params) : Prop where
  good : Good P
  w1 : 1 ≤ P.w0
  w2 : P.w0 ≤ P.W
  half : P.d + P.d ≤ P.D

theorem col_spec (hP : Fit P) {δ : ℕ} (hδ : δ ≤ P.d) (x : ℕ) :
    ∃ ξ : CAP.Wsos.Poly, Bd ξ (nmon δ * 2 ^ (P.w0 - 1)) δ ∧
      (((x &&& (CAP.mask P.w0 * mon P δ) : ℕ) : ℤ) - ((2 ^ (P.w0 - 1) * mon P δ : ℕ) : ℤ)) =
        ev P ξ := by
  have hm : mon P δ = monoN P δ := nth_monos P (Nat.lt_succ_of_le hδ)
  rw [hm]
  exact masked_exists P hP.good.layout hP.good.first hP.good.order hP.good.slots hP.w1 hP.w2
    (by have := hP.half; omega) x

/-- The integer polynomial of a masked column. -/
def colZ (hP : Fit P) {δ : ℕ} (hδ : δ ≤ P.d) (x : ℕ) : CAP.Wsos.Poly := (col_spec hP hδ x).choose

theorem sq_spec (hP : Fit P) {δ : ℕ} (hδ : δ ≤ P.d) (col : ℕ → ℕ) : ∀ r : ℕ,
    Bd (∑ c ∈ Finset.range r, colZ hP hδ (col c) ^ 2)
      (r * ((nmon δ * 2 ^ (P.w0 - 1)) * (nmon δ * 2 ^ (P.w0 - 1)))) (δ + δ) ∧
    ((sqSum (CAP.mask P.w0 * mon P δ) (2 ^ (P.w0 - 1) * mon P δ) col r : ℕ) : ℤ) =
      ev P (∑ c ∈ Finset.range r, colZ hP hδ (col c) ^ 2)
  | 0 => ⟨by simpa using Bd.zero.mono (Nat.zero_le _) (Nat.zero_le _), by simp [sqSum]⟩
  | r + 1 => by
    obtain ⟨hB, hev⟩ := sq_spec hP hδ col r
    have hξB : Bd (colZ hP hδ (col r)) (nmon δ * 2 ^ (P.w0 - 1)) δ :=
      (col_spec hP hδ (col r)).choose_spec.1
    have hξ : (((col r &&& (CAP.mask P.w0 * mon P δ) : ℕ) : ℤ) -
        ((2 ^ (P.w0 - 1) * mon P δ : ℕ) : ℤ)) = ev P (colZ hP hδ (col r)) :=
      (col_spec hP hδ (col r)).choose_spec.2
    refine ⟨?_, ?_⟩
    · rw [Finset.sum_range_succ]
      have := hB.add ((hξB.mul hξB).congr
        (by ring : colZ hP hδ (col r) * colZ hP hδ (col r) = colZ hP hδ (col r) ^ 2))
      refine this.mono (le_of_eq ?_) le_rfl
      ring
    · rw [Finset.sum_range_succ, sqSum_succ, Nat.cast_add, hev, sqAbs_cast, map_add, map_pow, ← hξ]

def squares (hP : Fit P) (eq δ : ℕ) (hδ : δ ≤ P.d) (b : Block) : E P where
  pos := sqSum (CAP.mask P.w0 * mon P δ) (2 ^ (P.w0 - 1) * mon P δ) b.col b.rank
  neg := 0
  den := 4 ^ eq
  mass := b.rank * ((nmon δ * 2 ^ (P.w0 - 1)) * (nmon δ * 2 ^ (P.w0 - 1)))
  degree := δ + δ
  F := ∑ c ∈ Finset.range b.rank, colZ hP hδ (b.col c) ^ 2
  dpos := by positivity
  exact_eval := by
    rw [Nat.cast_zero, sub_zero]
    exact (sq_spec hP hδ b.col b.rank).2
  bound := (sq_spec hP hδ b.col b.rank).1

/-- The real column of a block. -/
def colR (hP : Fit P) (eq δ : ℕ) (hδ : δ ≤ P.d) (b : Block) (c : Fin b.rank) : RP :=
  C (((2:ℝ) ^ eq)⁻¹) * up (colZ hP hδ (b.col c))

theorem poly_squares (hP : Fit P) (eq δ : ℕ) (hδ : δ ≤ P.d) (b : Block) :
    (squares hP eq δ hδ b).poly = ∑ c : Fin b.rank, colR hP eq δ hδ b c ^ 2 := by
  change C ((((4 ^ eq : ℕ)) : ℝ)⁻¹) * up (∑ c ∈ Finset.range b.rank, colZ hP hδ (b.col c) ^ 2) = _
  have h : (((4 ^ eq : ℕ)) : ℝ)⁻¹ = (((2:ℝ) ^ eq)⁻¹) ^ 2 := by
    have h4 : (4:ℝ) ^ eq = (2 ^ eq) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    push_cast
    rw [h4, inv_pow]
  rw [map_sum, Finset.mul_sum,
    ← Fin.sum_univ_eq_sum_range (fun c => C ((((4 ^ eq : ℕ)) : ℝ)⁻¹) * up (colZ hP hδ (b.col c) ^ 2))]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [colR, map_pow, mul_pow, ← C_pow, h]

/-! ## The comparison with a Chebyshev remainder -/

def modulus (P : Params) : ℕ := Nat.shiftLeft 1 (Nat.mul P.W P.slots)
def maskM (P : Params) : ℕ := Nat.sub (modulus P) 1

def ch (P : Params) (n : ℕ) : CAP.Wsos.Poly :=
  chOutV P.wN (X 0) (X 1) (X 2) (P.D+1) 0 n

def chR (P : Params) (n : ℕ) : RP :=
  chOutV P.wN (X 0) (X 1) (X 2) (P.D+1) 0 n

theorem up_ch (P : Params) (n : ℕ) : up (ch P n) = chR P n := by
  unfold ch chR
  rw [map_chOutV up, up_X, up_X, up_X]

/-- `S * u` is the difference of the Chebyshev combinations with the digits `p` and `n`. -/
def check (S : ℕ) (u : E P) (p n : ℕ) : Bool :=
  let k := S / u.den
  Nat.blt 0 S &&
  Nat.beq (k * u.den) S &&
  Nat.ble u.degree P.D &&
  Nat.blt (k * u.mass + (chebSum P p * 3^P.D + chebSum P n * 3^P.D)) (2^(P.W-1)) &&
  Nat.beq (Nat.land (k * u.pos + chebVal P (modulus P) (maskM P) n) (maskM P))
    (Nat.land (k * u.neg + chebVal P (modulus P) (maskM P) p) (maskM P))

theorem ch_bound (P : Params) (n : ℕ) : Bd (ch P n) (chebSum P n * 3^P.D) P.D := by
  rw [chebSum_eq]
  exact chOutV_bd _ _ _ _ _ (by omega)

theorem residue (P : Params) (k a b p n : ℕ)
    (hk : Nat.land (k*a + chebVal P (modulus P) (maskM P) n) (maskM P) =
      Nat.land (k*b + chebVal P (modulus P) (maskM P) p) (maskM P)) :
    (k : ℤ) * ((a:ℤ) - b) - (ev P (ch P p) - ev P (ch P n)) ≡ 0 [ZMOD (2:ℤ)^Mb P] := by
  have hM : CAP.Wsos.Mod P (modulus P) (maskM P) := mod_of P
  have ha := ((Rep.natCast (P:=P) (k*a)).add (chebVal_rep hM n)).land hM
  have hb := ((Rep.natCast (P:=P) (k*b)).add (chebVal_rep hM p)).land hM
  have ho : ev P (C ((k*a : ℕ):ℤ) + ch P n) ≡
      ev P (C ((k*b : ℕ):ℤ) + ch P p) [ZMOD (2:ℤ)^Mb P] :=
    (Int.ModEq.symm ha).trans (show Rep P (Nat.land (k*a + chebVal P (modulus P) (maskM P) n) (maskM P))
      (C ((k*b : ℕ):ℤ) + ch P p) from by rw [hk]; exact hb)
  simp only [map_add, show ∀ c, ev P (C c) = c from fun _ => eval_C _, Nat.cast_mul] at ho
  convert! ho.sub (Int.ModEq.refl ((k:ℤ)*b + ev P (ch P p))) using 1 <;> ring

theorem matches_zero (gp : Good P) {S : ℕ} {u : E P} {p n : ℕ} (h : check S u p n = true) :
    C ((S / u.den : ℕ) : ℤ) * u.F = ch P p - ch P n := by
  simp only [check, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  have hk := Nat.eq_of_beq_eq_true h.2
  have hB := ((u.bound.mono le_rfl h.1.1.2).smul (S / u.den)).sub
    ((ch_bound P p).sub (ch_bound P n))
  refine sub_eq_zero.mp (kron_zero P gp.layout gp.first gp.order gp.slots gp.width
    hB h.1.2 ?_)
  rw [map_sub, map_sub, map_mul, ← u.exact_eval]
  simpa only [ev, eval_C] using residue P _ _ _ p n hk

theorem check_poly (gp : Good P) {S : ℕ} {u : E P} {p n : ℕ} (h : check S u p n = true) :
    u.poly = C ((S:ℝ)⁻¹) * (chR P p - chR P n) := by
  have hz := matches_zero gp h
  simp only [check, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  have hS : 0 < S := h.1.1.1.1
  have hk : (S / u.den) * u.den = S := Nat.eq_of_beq_eq_true h.1.1.1.2
  have hS' : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.ne'
  have hk' : ((S / u.den : ℕ) : ℝ) * (u.den : ℝ) = S := by exact_mod_cast hk
  have hk0 : ((S / u.den : ℕ) : ℝ) ≠ 0 := fun h0 => hS' (by rw [← hk', h0, zero_mul])
  have e := congrArg up hz
  rw [map_mul, up_C, map_sub, up_ch, up_ch, Int.cast_natCast] at e
  rw [← e, E.poly, ← mul_assoc, ← C_mul]
  congr 2
  rw [← hk', mul_inv, mul_right_comm, inv_mul_cancel₀ hk0, one_mul]

/-! ## The remainder as a list of Chebyshev terms -/

section Flat
variable {A : Type*} [CommRing A]

def dterm (x y z : A) (t : ℕ × ℕ × ℕ × ℕ) : A :=
  (t.1 : A) * (tV x t.2.1 * tV y t.2.2.1 * tV z t.2.2.2)

def inL (wN k2 k3 n Cr : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  (List.range n).map fun i => (CAP.slot wN Cr i, i, k2, k3)

def midL (wN k3 : ℕ) : ℕ → ℕ → ℕ → List (ℕ × ℕ × ℕ × ℕ)
  | 0, _, _ => []
  | j+1, k2, Cr => inL wN k2 k3 (j+1) Cr ++ midL wN k3 j (k2+1) (Cr >>> (wN * (j+1)))

def outL (wN : ℕ) : ℕ → ℕ → ℕ → List (ℕ × ℕ × ℕ × ℕ)
  | 0, _, _ => []
  | j+1, k3, Cr => midL wN k3 (j+1) 0 Cr ++ outL wN j (k3+1) (Cr >>> (wN * ((j+1) * (j+2) / 2)))

theorem inL_sum (wN : ℕ) (x y z : A) (k2 k3 n Cr : ℕ) :
    ((inL wN k2 k3 n Cr).map (dterm x y z)).sum = tV z k3 * (tV y k2 * chInV wN x n Cr) := by
  unfold chInV inL
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_append, List.sum_append, ih,
      Finset.sum_range_succ]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, dterm, add_zero]
    ring

theorem midL_sum (wN : ℕ) (x y z : A) (k3 : ℕ) : ∀ j k2 Cr,
    ((midL wN k3 j k2 Cr).map (dterm x y z)).sum = tV z k3 * chMidV wN x y j k2 Cr
  | 0, _, _ => by simp [midL, chMidV]
  | j+1, k2, Cr => by
    rw [midL, List.map_append, List.sum_append, inL_sum, midL_sum wN x y z k3 j, chMidV]
    ring

theorem outL_sum (wN : ℕ) (x y z : A) : ∀ j k3 Cr,
    ((outL wN j k3 Cr).map (dterm x y z)).sum = chOutV wN x y z j k3 Cr
  | 0, _, _ => by simp [outL, chOutV]
  | j+1, k3, Cr => by
    rw [outL, List.map_append, List.sum_append, midL_sum, outL_sum wN x y z j, chOutV]

end Flat

def dig (L : List (ℕ × ℕ × ℕ × ℕ)) : ℕ := (L.map (·.1)).sum

theorem dig_append (L L' : List (ℕ × ℕ × ℕ × ℕ)) : dig (L ++ L') = dig L + dig L' := by
  simp [dig]

theorem inL_dig (wN k2 k3 n Cr : ℕ) : dig (inL wN k2 k3 n Cr) = dsT wN n Cr := by
  unfold dig inL dsT
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_append, List.sum_append, ih,
      Finset.sum_range_succ]
    simp

theorem midL_dig (wN k3 : ℕ) : ∀ j k2 Cr, dig (midL wN k3 j k2 Cr) = dsT wN (CAP.Wsos.tri j) Cr
  | 0, _, _ => by simp [midL, dig, CAP.Wsos.tri, dsT]
  | j+1, k2, Cr => by
    rw [midL, dig_append, inL_dig, midL_dig wN k3 j, CAP.Wsos.tri_succ, dsT_add wN (j + 1) (CAP.Wsos.tri j) Cr]

theorem outL_dig (wN : ℕ) : ∀ j k3 Cr, dig (outL wN j k3 Cr) = dsT wN (tet j) Cr
  | 0, _, _ => by simp [outL, dig, tet, dsT]
  | j+1, k3, Cr => by
    rw [outL, dig_append, midL_dig, outL_dig wN j]
    show _ = dsT wN (CAP.Wsos.tri (j + 1) + tet j) Cr
    rw [dsT_add]
    rfl

def remOfList (c : ℝ) (L : List (ℝ × (Fin 3 → ℕ))) : Remainder :=
  ⟨c, L.length, fun a => (L.get a).2, fun a => (L.get a).1⟩

theorem remOfList_poly (c : ℝ) (L : List (ℝ × (Fin 3 → ℕ))) :
    (remOfList c L).poly = C c + (L.map fun t => (C t.1 : RP) * tensor t.2).sum := by
  simp only [Remainder.poly, remOfList, List.get_eq_getElem]
  exact congrArg _ (Fin.sum_univ_fun_getElem L (fun t => (C t.1 : RP) * tensor t.2))

theorem remOfList_floor (c : ℝ) (L : List (ℝ × (Fin 3 → ℕ))) :
    (remOfList c L).floor = c - (L.map fun t => |t.1|).sum := by
  simp only [Remainder.floor, remOfList, List.get_eq_getElem]
  exact congrArg _ (Fin.sum_univ_fun_getElem L (fun t => |t.1|))

def digits (P : Params) (S : ℕ) (σ : ℝ) (N : ℕ) : List (ℝ × (Fin 3 → ℕ)) :=
  (outL P.wN (P.D+1) 0 N).map fun t => (σ * (t.1:ℝ) / S, ![t.2.1, t.2.2.1, t.2.2.2])

/-- The remainder with the constant `(cp - cn) / S` and the digits of `p` and `n` over `S`. -/
def tailOf (P : Params) (S cp cn p n : ℕ) : Remainder :=
  remOfList (((cp:ℝ) - cn) / S) (digits P S 1 p ++ digits P S (-1) n)

theorem digit_term (S : ℕ) (σ : ℝ) (t : ℕ × ℕ × ℕ × ℕ) :
    (C (σ * (t.1:ℝ) / S) : RP) * tensor ![t.2.1, t.2.2.1, t.2.2.2] =
      C (σ / S) * dterm (X 0) (X 1) (X 2) t := by
  show (C (σ * (t.1:ℝ) / S) : RP) * (tV (X 0) t.2.1 * tV (X 1) t.2.2.1 * tV (X 2) t.2.2.2) =
    C (σ / S) * ((t.1 : RP) * (tV (X 0) t.2.1 * tV (X 1) t.2.2.1 * tV (X 2) t.2.2.2))
  rw [show σ * (t.1:ℝ) / S = σ / S * (t.1:ℝ) by ring, C_mul,
    show (C (t.1:ℝ) : RP) = (t.1 : RP) from map_natCast C t.1]
  ring

theorem digits_sum (P : Params) (S : ℕ) (σ : ℝ) (N : ℕ) :
    ((digits P S σ N).map fun t => (C t.1 : RP) * tensor t.2).sum = C (σ / S) * chR P N := by
  unfold digits chR
  rw [List.map_map, ← outL_sum P.wN (X 0 : RP) (X 1) (X 2) (P.D+1) 0 N, ← List.sum_map_mul_left]
  exact congrArg List.sum (List.map_congr_left fun t _ => digit_term S σ t)

theorem tailOf_poly (P : Params) (S cp cn p n : ℕ) :
    (tailOf P S cp cn p n).poly =
      C (((cp:ℝ) - cn) / S) + C ((S:ℝ)⁻¹) * (chR P p - chR P n) := by
  rw [tailOf, remOfList_poly, List.map_append, List.sum_append, digits_sum, digits_sum]
  rw [show (1:ℝ) / S = (S:ℝ)⁻¹ from one_div _, show (-1:ℝ) / S = -(S:ℝ)⁻¹ by ring, C_neg]
  ring

theorem sum_abs (S : ℕ) (σ : ℝ) (hσ : |σ| = 1) (L : List (ℕ × ℕ × ℕ × ℕ)) :
    (L.map ((fun t : ℝ × (Fin 3 → ℕ) => |t.1|) ∘
      fun t : ℕ × ℕ × ℕ × ℕ => (σ * (t.1:ℝ) / S, ![t.2.1, t.2.2.1, t.2.2.2]))).sum =
      ((dig L : ℕ) : ℝ) / S := by
  induction L with
  | nil => simp [dig]
  | cons t L ih =>
    rw [List.map_cons, List.sum_cons, ih]
    simp only [dig, List.map_cons, List.sum_cons, Function.comp_apply, Nat.cast_add, add_div,
      abs_div, abs_mul, hσ, one_mul, Nat.abs_cast]

theorem digits_abs (P : Params) (S : ℕ) (σ : ℝ) (hσ : |σ| = 1) (N : ℕ) :
    ((digits P S σ N).map fun t => |t.1|).sum = (chebSum P N : ℝ) / S := by
  unfold digits
  rw [List.map_map, chebSum_eq, ← outL_dig P.wN (P.D+1) 0 N]
  exact sum_abs S σ hσ _

theorem tailOf_floor (P : Params) (S cp cn p n : ℕ) :
    (tailOf P S cp cn p n).floor = ((cp:ℝ) - cn - chebSum P p - chebSum P n) / S := by
  rw [tailOf, remOfList_floor, List.map_append, List.sum_append,
    digits_abs P S 1 (by norm_num), digits_abs P S (-1) (by norm_num)]
  ring

/-! ## Witnesses -/

def witBase (r : Remainder) : Witness := ⟨0, Fin.elim0, Fin.elim0, r⟩

theorem witBase_expand (r : Remainder) (d : RP) : (witBase r).expand d = r.poly := by
  show r.poly + ∑ a : Fin 0, Weight.poly d (Fin.elim0 a) * (Fin.elim0 a : RP) ^ 2 = r.poly
  rw [Fin.sum_univ_zero, add_zero]

def witAdd (W : Witness) (w : Weight) {m : ℕ} (col : Fin m → RP) : Witness :=
  ⟨W.n + m, Fin.append W.weight (fun _ => w), Fin.append W.column col, W.tail⟩

theorem witAdd_expand (W : Witness) (w : Weight) {m : ℕ} (col : Fin m → RP) (d : RP) :
    (witAdd W w col).expand d = W.expand d + Weight.poly d w * ∑ a, col a ^ 2 := by
  show W.tail.poly + ∑ a : Fin (W.n + m), Weight.poly d (Fin.append W.weight (fun _ => w) a) *
      Fin.append W.column col a ^ 2 =
    (W.tail.poly + ∑ a, Weight.poly d (W.weight a) * W.column a ^ 2) +
      Weight.poly d w * ∑ a, col a ^ 2
  rw [Fin.sum_univ_add, Finset.mul_sum]
  simp only [Fin.append_left, Fin.append_right]
  ring

/-- Renaming of the three variables. -/
def ren (σ : Fin 3 → Fin 3) : RP →+* RP := (MvPolynomial.rename σ : RP →ₐ[ℝ] RP).toRingHom

@[simp] theorem ren_X (σ : Fin 3 → Fin 3) (a : Fin 3) : ren σ (X a) = X (σ a) := rename_X σ a
@[simp] theorem ren_C (σ : Fin 3 → Fin 3) (r : ℝ) : ren σ (C r) = C r := rename_C σ r

def s01 : Fin 3 → Fin 3 := ![1, 0, 2]
def s12 : Fin 3 → Fin 3 := ![0, 2, 1]
@[simp] theorem s01_0 : s01 0 = 1 := rfl
@[simp] theorem s01_1 : s01 1 = 0 := rfl
@[simp] theorem s01_2 : s01 2 = 2 := rfl
@[simp] theorem s12_0 : s12 0 = 0 := rfl
@[simp] theorem s12_1 : s12 1 = 2 := rfl
@[simp] theorem s12_2 : s12 2 = 1 := rfl

def wMap (σ : Fin 3 → Fin 3) : Weight → Weight
  | .one => .one
  | .lo a => .lo (σ a)
  | .hi a => .hi (σ a)
  | .det => .det

def rMap (σ : Fin 3 → Fin 3) (r : Remainder) : Remainder :=
  ⟨r.c, r.n, fun a => r.powers a ∘ σ, r.coeff⟩

def witMap (σ : Fin 3 → Fin 3) (W : Witness) : Witness :=
  ⟨W.n, fun a => wMap σ (W.weight a), fun a => ren σ (W.column a), rMap σ W.tail⟩

theorem ren_tensor01 (k : Fin 3 → ℕ) : ren s01 (tensor k) = tensor (k ∘ s01) := by
  simp only [tensor, map_mul, map_tV, ren_X, Function.comp_apply, s01_0, s01_1, s01_2]
  ring

theorem ren_tensor12 (k : Fin 3 → ℕ) : ren s12 (tensor k) = tensor (k ∘ s12) := by
  simp only [tensor, map_mul, map_tV, ren_X, Function.comp_apply, s12_0, s12_1, s12_2]
  ring

theorem rMap_poly {σ : Fin 3 → Fin 3} (hσ : ∀ k, ren σ (tensor k) = tensor (k ∘ σ))
    (r : Remainder) : (rMap σ r).poly = ren σ r.poly := by
  simp only [Remainder.poly, rMap, map_add, map_sum, map_mul, ren_C, hσ]
  rfl

theorem wMap_poly (σ : Fin 3 → Fin 3) (d : RP) (w : Weight) :
    Weight.poly (ren σ d) (wMap σ w) = ren σ (Weight.poly d w) := by
  cases w <;> simp [Weight.poly, wMap]

theorem witMap_expand {σ : Fin 3 → Fin 3} (hσ : ∀ k, ren σ (tensor k) = tensor (k ∘ σ))
    (W : Witness) (d : RP) : (witMap σ W).expand (ren σ d) = ren σ (W.expand d) := by
  simp only [Witness.expand, witMap, map_add, map_sum, map_mul, map_pow, rMap_poly hσ, wMap_poly]
  rfl

theorem ren_circle (σ : Fin 3 → Fin 3) (u v w : RP) :
    ∀ m, ren σ (circle u v w m) = circle (ren σ u) (ren σ v) (ren σ w) m
  | 0 => by simp [circle]
  | 1 => by simp [circle]
  | n+2 => by
    simp only [circle, map_sub, map_mul, map_pow, map_one, map_ofNat, ren_circle σ u v w (n+1),
      ren_circle σ u v w n]

theorem circle_comm (u v w : RP) : ∀ m, circle u v w m = circle v u w m
  | 0 => rfl
  | 1 => by simp [circle, mul_comm]
  | n+2 => by
    rw [circle, circle, circle_comm u v w (n+1), circle_comm u v w n, mul_comm u v,
      mul_comm (1 - u^2) (1 - v^2)]

end Thomson18.Labelled.K
