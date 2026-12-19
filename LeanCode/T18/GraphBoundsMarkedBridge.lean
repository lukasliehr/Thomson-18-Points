import T18.MarkedCellFolded
import T18.MarkedBoxCache

/-! The ten C03 common boxes. For s = √δ, the squares
(250s²−235s+51)² and (20s−13)² give global rational lower and upper
bounds. Each of the resulting tests is polynomial on product coordinates. -/
noncomputable section
namespace Thomson18.Marked.Special
open Box12

set_option maxHeartbeats 1100000
set_option maxRecDepth 4000

def Common (u : ℝ) := 25/100 ≤ u ∧ u ≤ 744/1000
def Knot (t : ℝ) := 25/100 ≤ t ∧ t ≤ 45/100

variable {t u v : ℝ}

theorem Knot.common (ht : Knot t) : Common t :=
  ⟨ht.1,ht.2.trans (by norm_num)⟩

theorem Common.interval (hu : Common u) : Interval u :=
  ⟨(by norm_num : (-1:ℝ) ≤ 25/100).trans hu.1, hu.2⟩

theorem Common.pos (hu : Common u) : 0 ≤ u :=
  (by norm_num : (0:ℝ) ≤ 25/100).trans hu.1

theorem Common.small (hu : Common u) : u ≤ 1 := hu.2.trans (by norm_num)

def lower (δ a b : ℝ) :=
  (62500*δ^2+80725*δ+2601)*a + (117500*δ^2+23970*δ)*b

def upper (δ a b : ℝ) := 520*a + (400*δ+169)*b

theorem radical {δ a b : ℝ} (hd : 0 ≤ δ)
    (h : 0 ≤ lower δ a b) (h' : 0 ≤ upper δ a b) : 0 ≤ a + b*Real.sqrt δ := by
  let w := Real.sqrt δ
  have hw : w^2 = δ := Real.sq_sqrt hd
  change 0 ≤ a + b*w
  rcases le_total b 0 with hb|hb
  · have hu : 520*w ≤ 400*δ+169 := by
      rw [← hw]
      linarith only [sq_nonneg (20*w-13)]
    unfold upper at h'
    linarith only [h',mul_le_mul_of_nonpos_left hu hb]
  · have hcoef : 117500*δ^2+23970*δ ≤ (62500*δ^2+80725*δ+2601)*w := by
      rw [← hw]
      linarith only [mul_nonneg (show 0 ≤ w from Real.sqrt_nonneg _)
        (sq_nonneg (250*w^2-235*w+51))]
    have hden : 0 < 62500*δ^2+80725*δ+2601 := by positivity
    unfold lower at h
    apply nonneg_of_mul_nonneg_right _ hden
    linarith only [h,mul_le_mul_of_nonneg_left hcoef hb]

def opening (i : Fin 19) : ℝ := ((endpoint i).opening:ℝ)/2^52
def normal (i : Fin 19) : ℝ := ((endpoint i).normal:ℝ)/2^52 * d₀ i

theorem data_bound : ∀ i : Fin 19, 16*|(endpoint i).opening| ≤ 2^52 ∧
    16*|(endpoint i).normal * ((endpoint i).slope:ℤ)| ≤ 2^52*10^15 := by decide +kernel

theorem opening_small (i : Fin 19) : |opening i| ≤ 1/16 := by
  have h : (16:ℝ)*|((endpoint i).opening:ℝ)| ≤ 2^52 := by exact_mod_cast (data_bound i).1
  rw [opening,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2^52)]
  linarith only [h]

theorem normal_small (i : Fin 19) : |normal i| ≤ 1/16 := by
  have h : (16:ℝ)*|((endpoint i).normal:ℝ) * (endpoint i).slope| ≤ 2^52*10^15 := by
    exact_mod_cast (data_bound i).2
  rw [normal,d₀,div_mul_div_comm,abs_div,
    abs_of_pos (by norm_num : (0:ℝ) < 2^52*10^15)]
  linarith only [h]

theorem mult_err {a b c d ε : ℝ} (ha : |a| ≤ 1/16) (hb : |b| ≤ 1) (he : |c-d| ≤ ε) :
    a*(d*b) - ε/16 ≤ a*(c*b) := by
  have h₁ : |(c-d)*b| ≤ ε :=
    (abs_mul _ _).trans_le ((mul_le_of_le_one_right (abs_nonneg _) hb).trans he)
  have h₂ := mul_le_mul ha h₁ (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at h₂
  linarith only [(abs_le.mp h₂).1]

def pc (i : Fin 19) (t u v m : ℝ) (a b c : Entry) :=
  minor i t u v a b c + (816*τ i)/16 +
    opening i * (b.D*(v-t*u)+c.D*(u-t*v)+a.D*((1-t^2)/8)) -
    (a.ε+b.ε+c.ε)/16 +
    ((endpoint i).charge:ℝ)/2^52 * (1-((endpoint i).common:ℝ)/16) -
    2*(∑ k, ReTerm i t u v (det u v t) k) -
    2*(∑ k, ReTerm i t v u (det u v t) k) - m

def qc (i : Fin 19) (t u v : ℝ) (b c : Entry) :=
  normal i * (b.D+c.D) - (b.ε+c.ε)/16 -
    2*(∑ k, ImTerm i t u v (det u v t) k) -
    2*(∑ k, ImTerm i t v u (det u v t) k)

variable {i : Fin 19} {a b c : Entry} {m : ℝ}

theorem pc_le (hd : 0 ≤ det u v t) (ht : Knot t) (hu : Common u) (hv : Common v)
    (ha : Valid i t a) (hb : Valid i u b) (hc : Valid i v c) (hm : mutualCost i t ≤ m) :
    pc i t u v m a b c ≤ Ppart i t u v 1 := by
  have hd' : 0 ≤ det t u v := hd.trans_eq (by unfold det; ring)
  have hd'' : 0 ≤ det t v u := hd.trans_eq (by unfold det; ring)
  have hm' := minor_le ht.common.interval hu.interval hv.interval hd' ha hb hc
  have hw : |(1-t^2)/8| ≤ 1 := by
    have hh := pow_le_pow_left₀ ht.common.pos ht.common.small 2
    exact abs_le.mpr ⟨by linarith only [hh],by linarith only [sq_nonneg t]⟩
  have h₁ := mult_err (opening_small i) hw (estimate ht.common.interval ha).2
  have h₂ := mult_err (opening_small i) (tangential ht.common.interval hu.interval hd')
    (estimate hu.interval hb).2
  have h₃ := mult_err (opening_small i) (tangential ht.common.interval hv.interval hd'')
    (estimate hv.interval hc).2
  have ht' : chord t ^ 3*((1-t^2)/8) = (1+t)*chord t/16 := by
    linear_combination (1+t)*chord t/16 * chord_sq ht.common.interval
  rw [ht'] at h₁
  unfold pc Ppart offset
  change _ ≤ L i t u v + (816 * τ i)/16 + opening i * _ + _ - _ - _ - _
  linarith only [h₁,h₂,h₃,hm',hm]

theorem qc_le (hu : Common u) (hv : Common v) (hb : Valid i u b) (hc : Valid i v c) :
    qc i t u v b c ≤ Qpart i t u v := by
  have h₁ := mult_err (normal_small i) (by norm_num : |(1:ℝ)| ≤ 1) (estimate hu.interval hb).2
  have h₂ := mult_err (normal_small i) (by norm_num : |(1:ℝ)| ≤ 1) (estimate hv.interval hc).2
  unfold qc Qpart
  change _ ≤ normal i * _ - _ - _
  linarith only [h₁,h₂]

#print axioms pc_le
#print axioms qc_le
#print axioms radical
end Thomson18.Marked.Special

namespace Thomson18.Marked.Special
open Box12

structure Panel where
  patch : Patch
  cost : Uni.ProofData

def param (u : ℝ) := (1000*u-250)/494

def Panel.point (p : Panel) (u : ℝ) := p.patch.sample (param u)

structure Panel.Validated (p : Panel) (i : Fin 19) : Prop where
  lo : p.patch.lo = 250
  width : p.patch.width = 494
  present : p.patch.present = true
  costPos : 0 < p.cost.d
  table : ∀ u, Common u → Valid i u (p.point u)
  cap : ∀ t, Knot t → mutualCost i t ≤ p.cost.eval t

def Panel.left (p : Panel) (i : Fin 19) (t u v : ℝ) :=
  pc i t u v (p.cost.eval t) (p.point t) (p.point u) (p.point v)
def Panel.right (p : Panel) (i : Fin 19) (t u v : ℝ) :=
  qc i t u v (p.point u) (p.point v)

def interp (i j : Fin 19) (t a b : ℝ) := (t₀ j - t)*a + (t - t₀ i)*b

def left (i j : Fin 19) (p q : Panel) (t u v : ℝ) :=
  interp i j t (p.left i t u v) (q.left j t u v)
def right (i j : Fin 19) (p q : Panel) (t u v : ℝ) :=
  interp i j t (p.right i t u v) (q.right j t u v)

variable {i j : Fin 19} {p q : Panel} {t u v : ℝ}

theorem Panel.coord (h : p.Validated i) (u : ℝ) : p.patch.coord (param u) = u := by
  rw [Patch.coord,h.lo,h.width,param]
  push_cast
  ring

theorem Panel.ok (h : p.Validated i) : Cache.patchOK p.patch :=
  ⟨by rw [h.lo]; decide,by rw [h.width]; decide, h.present⟩

theorem Panel.pointwise (h : p.Validated i) (hd : 0 ≤ det u v t) (ht : Knot t) (hu : Common u) (hv : Common v) :
    p.left i t u v ≤ Ppart i t u v 1 ∧ p.right i t u v ≤ Qpart i t u v :=
  ⟨pc_le hd ht hu hv (h.table t ht.common) (h.table u hu) (h.table v hv) (h.cap t ht),
    qc_le hu hv (h.table u hu) (h.table v hv)⟩

theorem interp_mono (hl : t₀ i ≤ t) (hr : t ≤ t₀ j)
    {a b c d : ℝ} (ha : a ≤ c) (hb : b ≤ d) :
    interp i j t a b ≤ interp i j t c d :=
  add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hr))
    (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hl))

theorem estimated (hp : p.Validated i) (hq : q.Validated j)
    (hx : t₀ i ≤ t) (hy : t ≤ t₀ j) (ht : Knot t)
    (hu : Common u) (hv : Common v) (hd : 0 ≤ det u v t)
    (hl : 0 ≤ lower (det u v t) (left i j p q t u v) (right i j p q t u v))
    (hr : 0 ≤ upper (det u v t) (left i j p q t u v) (right i j p q t u v)) :
    0 ≤ Pmix i j t u v 1 + Qmix i j t u v 1 * Real.sqrt (det u v t) := by
  have a := Panel.pointwise hp hd ht hu hv
  have b := Panel.pointwise hq hd ht hu hv
  have he := (radical hd hl hr).trans (add_le_add
    (interp_mono hx hy a.1 b.1) (mul_le_mul_of_nonneg_right (interp_mono hx hy a.2 b.2)
      (Real.sqrt_nonneg _)))
  simp only [Pmix,Qmix,blend,one_mul,div_mul_eq_mul_div,← add_div]
  exact div_nonneg he (sub_nonneg.mpr (hx.trans hy))

def Tests (i j : Fin 19) (p q : Panel) : Prop :=
  ∀ t u v, Adjacent 1 i j → t₀ i ≤ t → t ≤ t₀ j →
    37/100 ≤ u → u ≤ 744/1000 → 37/100 ≤ v → v ≤ 744/1000 →
    0 ≤ lower (det u v t) (left i j p q t u v) (right i j p q t u v) ∧
    0 ≤ upper (det u v t) (left i j p q t u v) (right i j p q t u v)

def Band (i j : Fin 19) : Prop :=
  Adjacent 1 i j → ∀ x y z, Cell.HalfBox i j x y z → 37/100 ≤ Poly.dot y →
    Cell.positiveSign (Poly.left i j x y z 1) (Poly.right i j x y z 1)
      (det (Poly.dot y) (Poly.dot z) (Poly.dot x))

theorem band (hp : p.Validated i) (hq : q.Validated j) (h : Tests i j p q) : Band i j := by
  intro hij x y z c hy
  have h₁ : (25:ℝ) ≤ (endpoint i).knot := by exact_mod_cast (Cell.common_range i hij.left).1
  have h₂ : ((endpoint j).knot:ℝ) ≤ 45 := by exact_mod_cast (Cell.common_range j hij.right).2
  have ht : Knot (Poly.dot x) :=
    ⟨(div_le_div_of_nonneg_right h₁ (by norm_num : (0:ℝ) ≤ 100)).trans c.hl,
      c.hr.trans (div_le_div_of_nonneg_right h₂ (by norm_num))⟩
  have hu : Common (Poly.dot y) := ⟨(by norm_num : (25:ℝ)/100 ≤ 37/100).trans hy,c.u.2⟩
  have hv : Common (Poly.dot z) := ⟨hu.1.trans c.order,c.v.2⟩
  have hd := (Cell.chart_common hij c hy).hd
  apply (Cell.one_iff hd).mpr
  rw [Poly.clearing i j c.hx c.hy c.hz 1 1]
  obtain ⟨hl,hr⟩ := h _ _ _ hij c.hl c.hr hy c.u.2 (hy.trans c.order) c.v.2
  exact mul_nonneg (pow_nonneg (mul_nonneg (mul_nonneg c.hx.le c.hy.le) c.hz.le) 3)
    (estimated hp hq c.hl c.hr ht hu hv hd hl hr)

#print axioms band
end Thomson18.Marked.Special

/-! Signed extension slots and mutual loss of a C03 special endpoint.
Select the unique trailing slot before computing the univariate Gram row. -/
noncomputable section
namespace Thomson18.Marked.Special
open Box12 Box12.Code Crossing Finset

set_option maxHeartbeats 1300000
set_option maxRecDepth 10000

def idx (k : ℕ) (b : Bool) : ℕ := if b then 13-k+1 else 13-k

def slot (k : ℕ) (b : Bool) (i : ℕ) :=
  if i = idx k b then -R.nat 1 else R.nat 0

def row (D : Endpoint) (k : ℕ) (b : Bool) (f : ℕ → R) :=
  let n := (params k).n
  R.sum (fun i => if i = idx k b then
      -R.sum (fun j => entry D k i j * f j) n else R.nat 0) n

def d (D : Endpoint) := R.divide (R.nat D.slope) (10^15)

def angle (a δ : R) : ℕ → R × R
  | 0 => (R.nat 1,R.nat 0)
  | 1 => (a,R.nat 1)
  | n+2 =>
    let p := angle a δ (n+1)
    (a*p.1-δ*p.2,p.1+a*p.2)

def determinant (t u v : R) := R.nat 1 + R.nat 2*u*v*t-u^2-v^2-t^2

def extRe (D : Endpoint) (t u v : R) :=
  let δ := determinant t u v
  R.sum (fun k => row D k false (vec k u) *
    (d D ^ k * (angle (v-t*u) δ k).1)) 13

def extIm (D : Endpoint) (t u v : R) :=
  let δ := determinant t u v
  R.sum (fun k => row D k true (vec k u) *
    (d D ^ k * (angle (v-t*u) δ k).2)) 13

def chargeCost (D : Endpoint) (t : R) :=
  let p := R.nat 1-t^2
  R.divide (R.nat 4*R.sum (fun k =>
    row D k false (vec k t) * (d D*p)^k) 13 +
    R.nat 2*R.sum (fun k =>
      (row D k false (slot k false) + row D k true (slot k true)) *
        ((d D)^2*p)^k) 13) 16

def basisSlot (k : Fin 13) (b : Bool) (i : Ix k) : ℝ := if i.val = idx k b then -1 else 0

theorem slot_val (k : Fin 13) (b : Bool) (x y z : ℝ) (i : Ix k) :
    (slot k b i).val x y z = basisSlot k b i := by
  unfold slot basisSlot
  split <;> simp

theorem basisSlot_false (k : Fin 13) : basisSlot k false = rslot k := by
  ext i
  simp only [basisSlot,rslot,extra,idx]
  split_ifs <;> simp_all

theorem basisSlot_true (k : Fin 13) : basisSlot k true = islot k := by
  ext i
  by_cases h : i.val = 13-k.val
  · simp [basisSlot,islot,extra,idx,h]
  · simp only [basisSlot,islot,extra,idx,if_neg h]
    split_ifs <;> simp

theorem row_val (i : Fin 19) (k : Fin 13) (b : Bool) (f : ℕ → R) (x y z : ℝ) :
    (row (endpoint i) k b f).val x y z =
      bil i k (basisSlot k b) (fun j => (f j).val x y z) := by
  simp only [row,total_val,bil]
  refine sum_congr rfl fun l _ => ?_
  simp only [basisSlot,← mul_sum]
  split
  · rw [R.val_neg,total_val]
    simp only [R.val_mul,entry_val,neg_one_mul]
  · simp

theorem projR (i : Fin 19) (k : Fin 13) (t : R) (x y z : ℝ) :
    (row (endpoint i) k false (vec k t)).val x y z = RC i k (t.val x y z) := by
  simp only [row_val,basisSlot_false,vec_val,RC]

theorem projI (i : Fin 19) (k : Fin 13) (t : R) (x y z : ℝ) :
    (row (endpoint i) k true (vec k t)).val x y z = IC i k (t.val x y z) := by
  simp only [row_val,basisSlot_true,vec_val,IC]

theorem tail_val (i : Fin 19) (k : Fin 13) (x y z : ℝ) :
    (row (endpoint i) k false (slot k false) + row (endpoint i) k true (slot k true)).val x y z =
    tail i k := by
  simp only [R.val_add,row_val,slot_val,basisSlot_false,basisSlot_true,tail]

theorem d_val (i : Fin 19) (x y z : ℝ) : (d (endpoint i)).val x y z = d₀ i := by
  simp only [d,R.val_div _ _ (by decide : 0 < 10^15),R.val_nat,Nat.cast_pow,Nat.cast_ofNat,d₀]

theorem angle_val (a δ : R) (x y z : ℝ) : ∀ n,
    ((angle a δ n).1.val x y z,(angle a δ n).2.val x y z) =
    powers (a.val x y z) (δ.val x y z) n
  | 0 => by simp [angle,powers]
  | 1 => by simp [angle,powers]
  | n+2 => by
    rw [angle,powers,← angle_val a δ x y z (n+1)]
    simp only [R.val_sub,R.val_add,R.val_mul]

theorem determinant_val (t u v : R) (x y z : ℝ) : (determinant t u v).val x y z =
    det (u.val x y z) (v.val x y z) (t.val x y z) := by
  simp only [determinant,R.val_add,R.val_sub,R.val_nat,R.val_mul,R.val_pow,
    Nat.cast_one,Nat.cast_ofNat,det]

theorem re_val (i : Fin 19) (t u v : R) (x y z : ℝ) : (extRe (endpoint i) t u v).val x y z =
    ∑ k, ReTerm i (t.val x y z) (u.val x y z) (v.val x y z)
      (det (u.val x y z) (v.val x y z) (t.val x y z)) k := by
  simp only [extRe,total_val,R.val_mul,R.val_pow,projR,d_val,ReTerm]
  refine sum_congr rfl fun k _ => ?_
  have h := congrArg Prod.fst (angle_val (v-t*u) (determinant t u v) x y z k)
  simp only [R.val_sub,R.val_mul,determinant_val] at h
  rw [h]

theorem im_val (i : Fin 19) (t u v : R) (x y z : ℝ) : (extIm (endpoint i) t u v).val x y z =
    ∑ k, ImTerm i (t.val x y z) (u.val x y z) (v.val x y z)
      (det (u.val x y z) (v.val x y z) (t.val x y z)) k := by
  simp only [extIm,total_val,R.val_mul,R.val_pow,projI,d_val,ImTerm]
  refine sum_congr rfl fun k _ => ?_
  have h := congrArg Prod.snd (angle_val (v-t*u) (determinant t u v) x y z k)
  simp only [R.val_sub,R.val_mul,determinant_val] at h
  rw [h]

theorem cost_val (i : Fin 19) (t : R) (x y z : ℝ) : (chargeCost (endpoint i) t).val x y z =
    mutualCost i (t.val x y z) := by
  simp only [chargeCost,R.val_div _ _ (by decide : 0 < 16),R.val_add,total_val,
    R.val_mul,R.val_pow,R.val_sub,projR,d_val,R.val_nat,Nat.cast_ofNat,Nat.cast_one,mutualCost]
  simp only [← tail_val i _ x y z,R.val_add]

#print axioms re_val
#print axioms im_val
#print axioms cost_val
end Thomson18.Marked.Special

/-! C03 positive branch. Check two polynomials on the whole contact
square from the same circuits. Every trivariate coefficient is computed
by Lean from the endpoint records and checked univariate tables. -/
noncomputable section
namespace Thomson18.Marked.Special
open Box12 Box12.Code Crossing CAP CAP.Bernstein

set_option maxHeartbeats 1400000
set_option maxRecDepth 24000

def normT (x : R) := R.divide (R.nat 25 + R.nat 20*x) 100

def costOK (D : Endpoint) (p : Panel) (g : Uni.ProofData) :=
  let x := normT (R.onevar 0)
  Nat.blt 0 p.cost.d && Uni.verified 2600 (p.cost.poly x - chargeCost D x) g

variable {p q : Panel} {i : Fin 19} {t u v : ℝ}

theorem cost_bound {g : Uni.ProofData} (h : costOK (endpoint i) p g = true)
    (ht : Knot t) : mutualCost i t ≤ p.cost.eval t := by
  simp only [costOK,Bool.and_eq_true,Nat.blt_eq] at h
  let k := (100*t-25)/20
  have hk : 0 ≤ k := by unfold k; linarith only [ht.1]
  have hq : k ≤ 1 := by unfold k; linarith only [ht.2]
  have ha := Uni.verified_sound h.2 hk hq
  have he : (normT (R.onevar 0)).val k k k = t := by
    rw [normT,R.val_div _ _ (by decide : 0 < 100),R.val_add,R.val_mul,
      R.val_nat,R.val_nat,R.val_var]
    change ((25:ℕ) + ((20:ℕ):ℝ)*k) / ((100:ℕ):ℝ) = t
    push_cast
    unfold k
    ring
  rw [R.val_sub,cost_val,Uni.poly_val _ h.1,he] at ha
  exact sub_nonneg.mp ha

theorem validated {M : Model} {s : Patch.Tests} {g : Uni.ProofData}
    (hm : M.test (endpoint i) = true) (hs : Patch.signs M p.patch s = true)
    (hl : p.patch.lo = 250) (hw : p.patch.width = 494)
    (h : costOK (endpoint i) p g = true) : p.Validated i := by
  have hp : p.patch.present = true := by
    simp only [Patch.signs,Bool.and_eq_true] at hs
    exact hs.1.1.1.1.1
  have hc : 0 < p.cost.d := Nat.blt_eq.mp (Bool.and_eq_true_iff.mp h).1
  refine ⟨hl,hw,hp,hc,?_,fun _ => cost_bound h⟩
  intro u hu
  have h₁ : 0 ≤ param u := by unfold param; linarith only [hu.1]
  have h₂ : param u ≤ 1 := by unfold param; linarith only [hu.2]
  have he := Patch.valid hm hs h₁ h₂
  have hu' : p.patch.coord (param u) = u := by
    rw [Patch.coord,hl,hw,param]
    push_cast
    ring
  rw [hu'] at he
  exact he

def full (D : Endpoint) (p : Panel) :=
  mixed D + Cache.correction D p.patch p.patch p.patch

def approx (p : Panel) (x : R) := p.patch.d.poly (Cache.inverse p.patch x)

def lhs (D : Endpoint) (p : Panel) :=
  let x := R.onevar 0
  let y := R.onevar 1
  let z := R.onevar 2
  full D p + R.divide (R.nat 816 * dyad D.tau) 16 +
    dyad D.opening * (approx p y*(z-x*y)+approx p z*(y-x*z)+
      approx p x*R.divide (R.nat 1-x^2) 8) -
    R.divide (p.patch.eps+p.patch.eps+p.patch.eps) 16 +
    dyad D.charge * (R.nat 1-R.divide (R.nat D.common) 16) -
    R.nat 2*extRe D x y z - R.nat 2*extRe D x z y - p.cost.poly x

def rhs (D : Endpoint) (p : Panel) :=
  let x := R.onevar 0
  let y := R.onevar 1
  let z := R.onevar 2
  dyad D.normal * d D * (approx p y+approx p z) -
    R.divide (p.patch.eps+p.patch.eps) 16 -
    R.nat 2*extIm D x y z - R.nat 2*extIm D x z y

theorem full_val (h : p.Validated i) (x y z : ℝ) :
    (full (endpoint i) p).val x y z = minor i x y z (p.point x) (p.point y) (p.point z) := by
  rw [full,R.val_add,mixed_val]
  have he := Cache.sum_val (Panel.ok h) (Panel.ok h) (Panel.ok h) i (param x) (param y) (param z)
  simp only [Panel.coord h] at he
  exact he

theorem approx_val (h : p.Validated i) (a : R) (x y z : ℝ) :
    (approx p a).val x y z = (p.point (a.val x y z)).D := by
  have hd : 0 < p.patch.d.d := Nat.blt_eq.mp (Bool.and_eq_true_iff.mp h.present).2
  rw [approx,Uni.poly_val _ hd,Cache.inv_val (Panel.ok h) _ _ _ _ (param (a.val x y z))
      (Panel.coord h _).symm]
  rfl

theorem lhs_val (h : p.Validated i) (x y z : ℝ) : (lhs (endpoint i) p).val x y z =
    p.left i x y z := by
  simp only [lhs,R.val_add,R.val_sub,R.val_mul,full_val h,dyad_val,
    R.val_div _ _ (by decide : 0 < 16),R.val_div _ _ (by decide : 0 < 8),
    approx_val h,Patch.eps_val,re_val,Uni.poly_val _ h.costPos,R.val_pow,R.val_var,
    R.val_nat,Nat.cast_ofNat,Nat.cast_one]
  have hs : det (![x,y,z] 2) (![x,y,z] 1) (![x,y,z] 0) = det y z x := by
    change det z y x = det y z x
    unfold det
    ring
  simp only [hs]
  rfl

theorem rhs_val (h : p.Validated i) (x y z : ℝ) : (rhs (endpoint i) p).val x y z =
    p.right i x y z := by
  simp only [rhs,R.val_div _ _ (by decide : 0 < 16),R.val_sub,R.val_mul,R.val_add,dyad_val,d_val,approx_val h,Patch.eps_val,
    im_val,R.val_var,R.val_nat,Nat.cast_ofNat]
  have hs : det (![x,y,z] 2) (![x,y,z] 1) (![x,y,z] 0) = det y z x := by
    change det z y x = det y z x
    unfold det
    ring
  simp only [hs]
  rfl

def cut (i : Fin 19) := R.divide (R.int (endpoint i).knot) 100

def combine (i j : Fin 19) (a b : R) :=
  let x := R.onevar 0
  (cut j-x)*a + (x-cut i)*b

def main (i j : Fin 19) (p q : Panel) :=
  combine i j (lhs (endpoint i) p) (lhs (endpoint j) q)
def side (i j : Fin 19) (p q : Panel) :=
  combine i j (rhs (endpoint i) p) (rhs (endpoint j) q)

theorem combine_val (i j : Fin 19) (a b : R) (x y z : ℝ) : (combine i j a b).val x y z =
    interp i j x (a.val x y z) (b.val x y z) := by
  simp only [combine,cut,R.val_add,R.val_sub,R.val_mul,R.val_div _ _ (by decide : 0 < 100),
    R.val_var,R.val_int,Nat.cast_ofNat,interp,t₀]
  rfl

variable {j : Fin 19}

theorem main_val (hp : p.Validated i) (hq : q.Validated j) (x y z : ℝ) :
    (main i j p q).val x y z = left i j p q x y z := by
  rw [main,combine_val,lhs_val hp,lhs_val hq]
  rfl

theorem side_val (hp : p.Validated i) (hq : q.Validated j) (x y z : ℝ) :
    (side i j p q).val x y z = right i j p q x y z := by
  rw [side,combine_val,rhs_val hp,rhs_val hq]
  rfl

def smallRoot (i j : Fin 19) (p q : Panel) :=
  let δ := determinant (R.onevar 0) (R.onevar 1) (R.onevar 2)
  (R.nat 62500*δ^2+R.nat 80725*δ+R.nat 2601)*main i j p q +
    (R.nat 117500*δ^2+R.nat 23970*δ)*side i j p q

def largeRoot (i j : Fin 19) (p q : Panel) :=
  let δ := determinant (R.onevar 0) (R.onevar 1) (R.onevar 2)
  R.nat 520*main i j p q + (R.nat 400*δ+R.nat 169)*side i j p q

def paramsC (i j : Fin 19) (n : ℕ) : Params :=
  ⟨n,1792,1096,0,2^1690,(endpoint i).knot.toNat,
    ((endpoint j).knot-(endpoint i).knot).toNat,0,100,185,187,0,500,185,187,0,500⟩

def payload (K : Params) (a : R) :=
  let b := a.num.unsigned (kpt K.V (Nat.succ K.n))
  Nat.sub (Nat.add b.1 (Separation.Poly.bias K)) b.2

def checked (i j : Fin 19) (n : ℕ) (a : R) (g : CAP.Bernstein.Tree) :=
  let K := paramsC i j n
  let X := payload K a
  a.agreesR K X a.den && CAP.Bernstein.check K X g

theorem positive {n : ℕ} {a : R} {g : CAP.Bernstein.Tree} (h : checked i j n a g = true)
    (hij : Adjacent 1 i j) (hx : t₀ i ≤ t) (hy : t ≤ t₀ j)
    (hu : 37/100 ≤ u) (hu' : u ≤ 744/1000) (hv : 37/100 ≤ v) (hv' : v ≤ 744/1000) :
    0 ≤ a.val t u v := by
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
  rw [R.agreesR_sound a.pos ha]
  have hi : 0 ≤ (endpoint i).knot := le_trans (by decide : (0:ℤ) ≤ 25)
    (Cell.common_range i hij.left).1
  have he : ((endpoint i).knot.toNat:ℝ) = (endpoint i).knot := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg hi]
  have hg : (((endpoint j).knot - (endpoint i).knot).toNat:ℝ) =
      ((endpoint j).knot:ℝ) - (endpoint i).knot := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg (sub_nonneg.mpr hij.lt.le),Int.cast_sub]
  refine div_nonneg (CAP.Bernstein.check_sound _ _ _ hb t u v ?_ ?_ ?_ ?_ ?_ ?_).1
    (Nat.cast_nonneg _)
  · simp only [paramsC,Nat.cast_ofNat,Nat.cast_zero,sub_zero,he]; exact hx
  · simp only [paramsC,Nat.cast_ofNat,Nat.cast_zero,sub_zero,he,hg]
    unfold t₀ at hy
    linarith only [hy]
  all_goals (norm_num [paramsC]; linarith only [hu, hu', hv, hv'])

theorem proved {g₁ g₂ : CAP.Bernstein.Tree} (hp : p.Validated i) (hq : q.Validated j)
    (hs : checked i j 18 (smallRoot i j p q) g₁ = true)
    (hl : checked i j 14 (largeRoot i j p q) g₂ = true) : Band i j := by
  apply band hp hq
  intro t u v hij hx hy hu hu' hv hv'
  have hm := positive hs hij hx hy hu hu' hv hv'
  have hn := positive hl hij hx hy hu hu' hv hv'
  simp only [smallRoot,largeRoot,R.val_add,R.val_mul,R.val_nat,R.val_pow,Nat.cast_ofNat,
    determinant_val,main_val hp hq,side_val hp hq,R.val_var] at hm hn
  exact ⟨hm,hn⟩

#print axioms validated
#print axioms proved
end Thomson18.Marked.Special
