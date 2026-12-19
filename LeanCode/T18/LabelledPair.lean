import T18.LabelledCase

/-! Univariate Kronecker identity for a labelled pair. The maximum degree
is 21. Only a single axis is evaluated, so no 3D grid is materialized. -/
noncomputable section
namespace Thomson18.Labelled.K
open MvPolynomial Queue CAP.Wsos

def line : Params := ⟨2816,22,484,10165,21,10,0,0,0,0,0,0,0,0,0⟩

theorem line_good : Good line := by
  refine ⟨?_,by decide,by decide,by decide,by decide⟩
  change LayoutInj 21 22 484
  intro a b c d e f h1 h2 he
  have hc : c = f := by omega
  omega

abbrev F := E line

def coord (e : Side) (t : F) : F :=
  let y := (t + nat 1) * nat (2 * 10^9) - (nat e.1 + nat e.2)
  if Nat.blt e.1 e.2 then divide y (e.2 - e.1) else
    if Nat.blt e.2 e.1 then minus (divide y (e.1 - e.2)) else nat 0

theorem coord_eq (e : Side) (t : F) :
    (coord e t).poly = evalU t.poly (normU e) := by
  rw [normU,map_mul,map_sub,evalU_C,evalU_C,evalU_X]
  let v : ℝ := ((e.1:ℝ) / 10^9 - 1 + ((e.2:ℝ) / 10^9 - 1)) / 2
  have hx : ((t + nat 1) * nat (2 * 10^9) - (nat e.1 + nat e.2)).poly =
      C (2 * 10^9:ℝ) * (t.poly - C v) := by
    have he : (2 * 10^9:ℝ) * v = (e.1:ℝ) + e.2 - 2 * 10^9 := by unfold v; ring
    rw [poly_sub,poly_mul,poly_add,poly_add,poly_nat,poly_nat,poly_nat,poly_nat,
      Nat.cast_one,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_sub, ← C_mul,he]
    simp only [C_sub,C_add,map_one]
    ring
  dsimp only [coord]
  simp only [Nat.blt_eq]
  split_ifs with h h'
  · rw [poly_divide _ _ (by omega),hx, ← mul_assoc, ← C_mul, Nat.cast_sub h.le,inv_mul_eq_div]
  · have ht := h'
    rw [poly_minus,poly_divide _ _ (by omega),hx, ← mul_assoc, ← C_mul, Nat.cast_sub ht.le,
       ← neg_mul, ← C_neg, inv_mul_eq_div, ← div_neg_eq_neg_div, neg_sub]
  · have ht : e.2 = e.1 := le_antisymm (le_of_not_gt h)
      (le_of_not_gt h')
    simp [ht]

def sigma (f : Label → F) := sum 18 fun i => f (vertex i)

theorem poly_sigma (f : Label → F) :
    (sigma f).poly = ∑ i, (f i).poly :=
  (poly_sum 18 _).trans (Finset.sum_congr rfl fun i _ => by
    simp only [vertex,Nat.mod_eq_of_lt i.isLt,Fin.eta])

def extraF (pen : Bool) (i j : Label) (t : F) : F :=
  let c := Centers.target i j
  let τ := divide (dif c.toNat (-c).toNat) (2^40)
  if pen then minus (divide (power (t-τ) 2) 5000) else nat 0

def extraU (pen : Bool) := if pen then penaltyExtra else plainExtra

theorem poly_extra (pen : Bool) (i j : Label) (t : F) :
    (extraF pen i j t).poly = plug (extraU pen i j) t.poly := by
  have hz : ∀ c : ℤ, (c.toNat : ℝ) - (-c).toNat = c := fun c =>
    by cases c <;> simp
  change _ = evalU t.poly (extraU pen i j)
  cases pen
  · simp [extraF,extraU,plainExtra]
  · simp only [extraF, extraU, if_true, penaltyExtra, poly_minus,poly_divide _ _ (by decide : 0 < 5000),
      poly_divide _ _ (by decide : 0 < 2^40),poly_power,poly_sub,poly_dif,hz,
      Nat.cast_pow,Nat.cast_ofNat, map_neg,map_mul,map_pow,map_sub,evalU_C,evalU_X,
      Centers.tau,div_eq_inv_mul, mul_one]
    ring

namespace Raw

def legPart (R : Raw) (i j : Label) (t : F) : F :=
  sum R.d.nz fun l => dotE R.d.ncz R.d.ez
    (Dot.vec R.d.ncz R.zones (18*l+i.val)) (Dot.vec R.d.ncz R.zones (18*l+j.val)) * legE t l

theorem poly_legPart (R : Raw) (i j : Label) (w : ℕ) (t : F) :
    (R.legPart i j t).poly = (R.data w).zonalPoly i j t.poly := by
  rw [legPart,poly_sum]
  change _ = ∑ l : Fin R.d.nz, C ((R.zone l * (R.zone l).conjTranspose) i j) * legendre t.poly l.val
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [poly_mul,poly_leg,dotE,poly_quot,Dot.cast_dot R.d.ncz R.hd.zpos R.hd.zle _ _
    (Dot.valid_vec _ _ _) (Dot.valid_vec _ _ _),Matrix.mul_apply,Finset.sum_div]
  congr 2
  exact Finset.sum_congr rfl fun r _ => by
    rw [Matrix.conjTranspose_apply,star_trivial]; simp only [zone, div_mul_div_comm]

def rootE (R : Raw) (w : ℕ) (i j k : Label) (u v t : F) : F :=
  root R.d (R.ampRow i j) (R.ampRow i k) u v t (coord (ee w i j) u) (coord (ee w i k) v)

theorem poly_rootE (R : Raw) (w : ℕ) (i j k : Label) (u v t : F) :
    (R.rootE w i j k u v t).poly = (R.data w).rootPoly i j k u.poly v.poly t.poly := by
  rw [rootE,poly_root R.hd,coord_eq,coord_eq,
     R.root_eq w i j k _ _ _ _ _ rfl rfl]

def pairE (R : Raw) (w : ℕ) (pen : Bool) (i j : Label) (t : F) : F :=
  let x := coord (ee w i j) t
  let s := sigma fun k => if i ≠ k ∧ j ≠ k then sh R.d (R.shareRow i j k) x else nat 0
  let h := R.rootE w
  s + (h i i j (nat 1) t t + h i j i t (nat 1) t + h i j j t t (nat 1) +
       h j j i (nat 1) t t + h j i j t (nat 1) t + h j i i t t (nat 1)) +
      nat 2 * R.legPart i j t - extraF pen i j t

theorem poly_pairE (R : Raw) (w : ℕ) (pen : Bool) (i j : Label) (t : F) :
    (R.pairE w pen i j t).poly = (R.data w).pairPoly (extraU pen) i j t.poly := by
  simp only [pairE,poly_add,poly_sub,poly_mul,poly_sigma,apply_ite E.poly,poly_sh,coord_eq,
    poly_nat,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,map_zero,map_one,map_ofNat,
    poly_rootE,poly_extra,R.poly_legPart i j w t,Data.pairPoly,R.plug_share w i j _ _ _ rfl]

def chordE (q : Side) : F :=
  divide (nat q.1 + nat q.2 + dif q.2 q.1 * X0) (2 * 2^60)

theorem poly_chordE (q : Side) :
    (chordE q).poly = C (((q.1:ℝ)/2^60 + (q.2:ℝ)/2^60) / 2) +
      C (((q.2:ℝ)/2^60 - (q.1:ℝ)/2^60) / 2) * X 0 := by
  rw [chordE,poly_divide _ _ (by decide),poly_add,poly_add,poly_nat,poly_nat,
    poly_mul,poly_dif,poly_X0,mul_add, ← C_add, ← C_mul, ← mul_assoc, ← C_mul]
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  congr 2 <;> ring

def pLhs (R : Raw) (L : Ledger) (w : ℕ) (pen : Bool) (i j : Label) : F :=
  let r := chordE (L.edge (min i j) (max i j))
  nat 1 - r * R.pairE w pen i j (nat 1 - divide (power r 2) 2)

theorem chord_ne {L : Ledger} {w : ℕ} (h : L.chordCheck w = true)
    {i j : Vertex} (hij : i ≠ j) :
    (Ledger.select h i j).dist.lo = ((L.edge (min i j) (max i j)).1 : ℝ)/2^60 ∧
    (Ledger.select h i j).dist.hi = ((L.edge (min i j) (max i j)).2 : ℝ)/2^60 := by
  have e : Ledger.select h i j = Ledger.segment (Ledger.entry h (Ledger.min_lt_max hij)) := dif_pos hij
  exact ⟨congrArg (fun q : Segments => q.dist.lo) e, congrArg (fun q : Segments => q.dist.hi) e⟩

theorem poly_pairLine (R : Raw) (w : ℕ) (pen : Bool) (i j : Label) (r : F) :
    (nat 1 - r * R.pairE w pen i j (nat 1 - divide (power r 2) 2)).poly =
      1 - r.poly * (R.data w).pairPoly (extraU pen) i j (1 - C (1/2:ℝ)*r.poly^2) := by
  simp only [poly_sub,poly_nat,Nat.cast_one,map_one,poly_mul,poly_pairE,
    poly_divide _ _ (by decide : 0 < 2),poly_power,Nat.cast_ofNat,one_div]

theorem poly_pLhs (R : Raw) {L : Ledger} {w : ℕ} (h : L.chordCheck w = true)
    (pen : Bool) {i j : Vertex} (hij : i ≠ j) :
    let r := (Ledger.select h i j).dist.toSpan.affine 0
    (R.pLhs L w pen i j).poly =
      1 - r * (R.data w).pairPoly (extraU pen) i j (1 - C (1/2:ℝ)*r^2) := by
  have hi := chord_ne h hij
  simp only [pLhs,poly_pairLine,poly_chordE,Span.affine,hi.1,hi.2]

end Raw

structure LineBlock where
  deg : ℕ
  rank : ℕ
  exp : ℕ
  M : ℕ

def colE (b : LineBlock) (r : ℕ) : F :=
  sum b.deg fun a =>
    scaled (CAP.slot 45 b.M (a + b.deg*r)) b.exp * cheb X0 a

def blockE (b : LineBlock) : F :=
  sum b.rank fun r => power (colE b r) 2

def colP (b : LineBlock) (r : Fin b.rank) := (colE b r).poly

theorem block_eq (b : LineBlock) : (blockE b).poly = ∑ r, colP b r ^ 2 := by
  rw [blockE,poly_sum]
  exact Finset.sum_congr rfl fun _ _ => poly_power _ _

structure Minor where
  lo : LineBlock
  hi : LineBlock
  s : ℕ
  cp : ℕ
  cn : ℕ
  n : ℕ
  bits : ℕ
  p : ℕ
  neg : ℕ

namespace Minor

def polyE (m : Minor) : F :=
  divide (dif m.cp m.cn +
    sum m.n fun a => dif (CAP.slot m.bits m.p a) (CAP.slot m.bits m.neg a) * cheb X0 (a+1)) m.s

def tail (m : Minor) : Remainder :=
  ⟨((m.cp:ℝ)-m.cn)/m.s, m.n, fun a => ![a.val+1,0,0],
    fun a => ((CAP.slot m.bits m.p a : ℝ) - CAP.slot m.bits m.neg a)/m.s⟩

def sqE (m : Minor) : F :=
  (nat 1 + X0)*blockE m.lo + (nat 1-X0)*blockE m.hi

def witness (m : Minor) : Witness :=
  witAdd (witAdd (witBase m.tail) (.lo 0) (colP m.lo)) (.hi 0) (colP m.hi)

theorem tensor_x (a : ℕ) : tensor ![a,0,0] = tV (X 0) a := by
  change tV (X 0 : RP) a * tV (X 1) 0 * tV (X 2) 0 = _
  rw [tV, tV, mul_one, mul_one]

theorem poly_eq (m : Minor) (hs : 0 < m.s) : m.polyE.poly = m.tail.poly := by
  rw [polyE,poly_divide _ _ hs,poly_add,poly_sum,poly_dif,mul_add,Finset.mul_sum]
  simp only [poly_mul,poly_dif,poly_cheb,poly_X0,tail,Remainder.poly,tensor_x,
    div_eq_inv_mul, C_mul, mul_assoc]
  rfl

theorem witness_eq (m : Minor) (hs : 0 < m.s) :
    m.witness.expand 0 = (m.polyE + m.sqE).poly := by
  rw [witness,witAdd_expand,witAdd_expand,witBase_expand,poly_add,poly_eq m hs]
  simp only [sqE,Weight.poly,poly_add,poly_sub,poly_mul,poly_nat,
    Nat.cast_one,map_one,poly_X0,block_eq,add_assoc]

def digits (m : Minor) (n : ℕ) :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i acc => Nat.add acc
    (Nat.add (CAP.slot m.bits m.p i) (CAP.slot m.bits m.neg i))) n

theorem digits_sum (m : Minor) : ∀ n, (m.digits n : ℝ) =
    ∑ i : Fin n, ((CAP.slot m.bits m.p i.val : ℝ) + CAP.slot m.bits m.neg i.val)
  | 0 => by simp [digits]
  | n+1 => by
    rw [Fin.sum_univ_castSucc]
    show (((m.digits n + (CAP.slot m.bits m.p n + CAP.slot m.bits m.neg n) : ℕ) : ℝ)) = _
    rw [Nat.cast_add,Nat.cast_add,digits_sum m n]
    rfl

theorem floor_le (m : Minor) :
    ((m.cp:ℝ) - m.cn - (m.digits m.n : ℝ))/m.s ≤ m.tail.floor :=
  have hn : 0 ≤ (m.s:ℝ) := Nat.cast_nonneg _
  have ha : ∀ a b : ℕ, |((a:ℝ) - b)/m.s| ≤ ((a:ℝ)+b)/m.s := fun a b => by
    rw [abs_div,abs_of_nonneg hn]
    exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (by simp)) hn
  by
    rw [sub_div, digits_sum, Finset.sum_div]
    exact sub_le_sub le_rfl (Finset.sum_le_sum (s := Finset.univ (α := Fin m.n))
      fun i _ => ha (CAP.slot m.bits m.p i.val) (CAP.slot m.bits m.neg i.val))

def test (m : Minor) (r ℓ : ℕ) (f : F) : Bool :=
  Nat.blt 0 m.s &&
  (Nat.ble ((m.cn + m.digits m.n)*2^60*10^30) (m.cp*2^60*10^30 + ℓ*r*m.s) &&
   zeroTest (f - (m.polyE + m.sqE)))

theorem sound {m : Minor} {r ℓ : ℕ} {f : F} (h : m.test r ℓ f = true) (hr : 0 < r) :
    f.poly = m.witness.expand 0 ∧ 10^30 * loss m.witness.tail.floor ((r:ℝ)/2^60) ≤ ℓ :=
  have hs := Nat.blt_eq.mp (Bool.and_eq_true_iff.mp h).1
  have hh := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2
  have hp := zero_sound line_good hh.2
  have hw : (m.cn + (m.digits m.n:ℝ))*2^60*10^30 ≤ m.cp*(2:ℝ)^60*10^30 + ℓ*r*(m.s:ℝ) :=
    by exact_mod_cast Nat.ble_eq.mp hh.1
  have h₀ : (0:ℝ) < m.s := Nat.cast_pos.mpr hs
  have h₁ : (0:ℝ) < r := Nat.cast_pos.mpr hr
  have h₂ : (0:ℝ) ≤ (ℓ:ℝ)*r/(2^60*10^30) := by positivity
  have h₃ : -m.tail.floor ≤ (ℓ:ℝ)*r/(2^60*10^30) :=
    (neg_le_neg m.floor_le).trans (by
      rw [← neg_div, div_le_div_iff₀ h₀ (by positivity)]
      linarith only [hw])
  ⟨by rw [m.witness_eq hs]; exact sub_eq_zero.mp ((poly_sub _ _).symm.trans hp),
   show 10^30 * (max 0 (-m.tail.floor) / ((r:ℝ)/2^60)) ≤ (ℓ:ℝ) from by
     rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
     have h₄ := (le_div_iff₀ (by positivity)).mp (max_le h₂ h₃)
     linarith only [h₄]⟩
end Minor
end Thomson18.Labelled.K
