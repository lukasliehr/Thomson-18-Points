import T18.GraphBoundsMarkedBridge

/-! The noncommon branch has two ordered boxes according to the larger
of the two lateral products. One pair of polynomial checks treats both
normal orientations. All shape comparisons use the original knots. -/
noncomputable section
namespace Thomson18.Marked.Special.Exterior
open Box12 Crossing CAP CAP.Bernstein

set_option maxHeartbeats 1500000
set_option maxRecDepth 24000

def arg (p : Patch) (u : ℝ) := (1000*u-p.lo)/p.width

def point (p : Patch) (u : ℝ) := p.sample (arg p u)

def inside (p : Patch) (u : ℝ) : Prop :=
  (p.lo:ℝ) ≤ 1000*u ∧ 1000*u ≤ p.lo + (p.width:ℝ)

structure Good (p : Patch) (r : Fin 19) : Prop where
  ok : Cache.patchOK p
  valid : ∀ u, inside p u → Valid r u (point p u)

theorem physical {p : Patch} (h : Cache.patchOK p) (u : ℝ) : p.coord (arg p u) = u := by
  have hw : (0:ℝ) < p.width := by exact_mod_cast h.2.1
  rw [Patch.coord,arg,mul_div_cancel₀ _ hw.ne']
  ring

theorem good {r : Fin 19} {p : Patch} {m : Model} {g : Patch.Tests}
    (hm : m.test (endpoint r) = true) (hs : Patch.signs m p g = true)
    (h : Cache.patchOK p) : Good p r := by
  refine ⟨h,?_⟩
  intro u hu
  have hw : (0:ℝ) < p.width := by exact_mod_cast h.2.1
  have h₁ : 0 ≤ arg p u := div_nonneg (sub_nonneg.mpr hu.1) hw.le
  have h₂ : arg p u ≤ 1 := (div_le_one hw).mpr (by linarith only [hu.2])
  have he := Patch.valid hm hs h₁ h₂
  rw [physical h u] at he
  exact he

structure Trial where
  a : Patch
  b : Patch
  c : Patch
  cost : Uni.ProofData
  start : ℤ
  span : ℕ

def Trial.endp (p : Trial) (alt : Bool) := if alt then p.c else p.b
def Trial.affine (p : Trial) (x : R) :=
  R.divide (R.int p.start + R.nat p.span*x) 100

def Trial.upperOK (p : Trial) (D : Endpoint) (g : Uni.ProofData) :=
  let x := p.affine (R.onevar 0)
  Nat.blt 0 p.span && Nat.blt 0 p.cost.d &&
    Uni.verified 2600 (p.cost.poly x - chargeCost D x) g

structure Ready (p : Trial) (r : Fin 19) : Prop where
  first : Good p.a r
  low : Good p.b r
  high : Good p.c r
  costPos : 0 < p.cost.d
  cap : ∀ t, (p.start:ℝ) ≤ 100*t → 100*t ≤ p.start+(p.span:ℝ) →
    mutualCost r t ≤ p.cost.eval t

variable {p q : Trial} {r i j : Fin 19} {t u v : ℝ} {alt : Bool}

theorem Ready.last (h : Ready p r) (alt : Bool) : Good (p.endp alt) r := by
  cases alt
  · exact h.low
  · exact h.high

theorem ready {g : Uni.ProofData} (ha : Good p.a r) (hb : Good p.b r) (hc : Good p.c r)
    (h : p.upperOK (endpoint r) g = true) : Ready p r := by
  simp only [Trial.upperOK,Bool.and_eq_true,Nat.blt_eq] at h
  refine ⟨ha,hb,hc,h.1.2,?_⟩
  intro t ht hu
  let k := (100*t-p.start)/p.span
  have hw : (0:ℝ) < p.span := by exact_mod_cast h.1.1
  have hk : 0 ≤ k := div_nonneg (sub_nonneg.mpr ht) hw.le
  have hq : k ≤ 1 := (div_le_one hw).mpr (by linarith only [hu])
  have hz := Uni.verified_sound h.2 hk hq
  have he : (p.affine (R.onevar 0)).val k k k = t := by
    rw [Trial.affine,R.val_div _ _ (by decide : 0 < 100),R.val_add,R.val_mul,
      R.val_int,R.val_nat,R.val_var,Nat.cast_ofNat]
    change ((p.start:ℝ) + p.span*k) / 100 = t
    unfold k
    rw [mul_div_cancel₀ _ hw.ne']
    ring
  rw [R.val_sub,cost_val,Uni.poly_val _ h.1.2,he] at hz
  exact sub_nonneg.mp hz

def shape (i j : Fin 19) (p : Trial) : Bool := decide (
  p.a.lo ≤ 10*(endpoint i).knot ∧ 10*(endpoint j).knot ≤ p.a.lo+p.a.width ∧
  p.b.lo ≤ -1000 ∧ 370 ≤ p.b.lo+p.b.width ∧
  p.c.lo ≤ 370 ∧ 744 ≤ p.c.lo+p.c.width ∧
  p.start ≤ (endpoint i).knot ∧ (endpoint j).knot ≤ p.start+p.span)

structure Region (i j : Fin 19) (alt : Bool) (t u v : ℝ) : Prop where
  hl : t₀ i ≤ t
  hr : t ≤ t₀ j
  ht : Interval t
  hu : Interval u
  hv : Interval v
  hd : 0 ≤ det u v t
  small : u ≤ 37/100
  which : if alt then 37/100 ≤ v else v ≤ 37/100

theorem maxknot : ∀ j : Fin 19, (endpoint j).knot ≤ 60 := by decide +kernel

theorem regions {x y z : ℝ}
    (h : Cell.Chart i j x y z) (hu : Poly.dot y ≤ 37/100) :
    ∃ alt, Region i j alt (Poly.dot x) (Poly.dot y) (Poly.dot z) := by
  have hr : ((endpoint j).knot:ℝ) ≤ 60 := by
    exact_mod_cast maxknot j
  have ht : Interval (Poly.dot x) := ⟨(knot_bounds i).1.le.trans h.hl,
    h.hr.trans (by unfold t₀; linarith only [hr])⟩
  exact (le_total (Poly.dot z) (37/100)).elim
    (fun h₀ => ⟨false,h.hl,h.hr,ht,h.u,h.v,h.hd,hu,h₀⟩)
    (fun h₁ => ⟨true,h.hl,h.hr,ht,h.u,h.v,h.hd,hu,h₁⟩)

theorem values (hp : Ready p r) (hs : shape i j p = true)
    (c : Region i j alt t u v) :
    Valid r t (point p.a t) ∧ Valid r u (point p.b u) ∧
    Valid r v (point (p.endp alt) v) ∧ mutualCost r t ≤ p.cost.eval t := by
  unfold shape at hs
  obtain ⟨a,b,d,e,f,g,k,l⟩ := of_decide_eq_true hs
  have a' : (p.a.lo:ℝ) ≤ 10*(endpoint i).knot := by exact_mod_cast a
  have b' : (10:ℝ)*(endpoint j).knot ≤ p.a.lo+(p.a.width:ℝ) := by exact_mod_cast b
  have d' : (p.b.lo:ℝ) ≤ -1000 := by exact_mod_cast d
  have e' : (370:ℝ) ≤ p.b.lo+(p.b.width:ℝ) := by exact_mod_cast e
  have f' : (p.c.lo:ℝ) ≤ 370 := by exact_mod_cast f
  have g' : (744:ℝ) ≤ p.c.lo+(p.c.width:ℝ) := by exact_mod_cast g
  have k' : (p.start:ℝ) ≤ (endpoint i).knot := by exact_mod_cast k
  have l' : ((endpoint j).knot:ℝ) ≤ p.start+(p.span:ℝ) := by exact_mod_cast l
  have hl := c.hl
  have hr := c.hr
  unfold t₀ at hl hr
  refine ⟨hp.first.valid t ⟨by linarith only [a',hl], by linarith only [b',hr]⟩,
    hp.low.valid u ⟨by linarith only [d',c.hu.1], by linarith only [e',c.small]⟩,?_,
    hp.cap t (by linarith only [k',hl]) (by linarith only [l',hr])⟩
  cases alt
  · have hm : v ≤ 37/100 := c.which
    exact hp.low.valid v ⟨by linarith only [d',c.hv.1], by linarith only [e',hm]⟩
  · have hm : 37/100 ≤ v := c.which
    exact hp.high.valid v ⟨by linarith only [f',hm], by linarith only [g',c.hv.2]⟩

def orient (s : Bool) (q : ℝ) := if s then q else -q

def shift (r : Fin 19) := ((endpoint r).charge:ℝ)/2^52

def firstTerm (r : Fin 19) (p : Trial) (alt : Bool) (t u v : ℝ) :=
  pc r t u v (p.cost.eval t) (point p.a t) (point p.b u) (point (p.endp alt) v) - shift r

def secondTerm (r : Fin 19) (p : Trial) (alt s : Bool) (t u v : ℝ) :=
  let b := point p.b u
  let c := point (p.endp alt) v
  orient s (normal r*(b.D+c.D) - 2*(∑ k, ImTerm r t u v (det u v t) k) -
    2*(∑ k, ImTerm r t v u (det u v t) k)) - (b.ε+c.ε)/16

theorem first_le (hp : Ready p r) (hs : shape i j p = true) (c : Region i j alt t u v) :
    firstTerm r p alt t u v ≤ Ppart r t u v 0 := by
  obtain ⟨ha,hb,hc,hm⟩ := values hp hs c
  have hd' : 0 ≤ det t u v := c.hd.trans_eq (by unfold det; ring)
  have hd'' : 0 ≤ det t v u := c.hd.trans_eq (by unfold det; ring)
  have hm' := minor_le c.ht c.hu c.hv hd' ha hb hc
  have hw : |(1-t^2)/8| ≤ 1 := by
    have hh : t^2 ≤ 1 := by nlinarith only [c.ht.1,c.ht.2]
    exact abs_le.mpr ⟨by linarith only [hh],by linarith only [sq_nonneg t]⟩
  have h₁ := mult_err (opening_small r) hw (estimate c.ht ha).2
  have h₂ := mult_err (opening_small r) (tangential c.ht c.hu hd') (estimate c.hu hb).2
  have h₃ := mult_err (opening_small r) (tangential c.ht c.hv hd'') (estimate c.hv hc).2
  have ht' : chord t ^ 3*((1-t^2)/8) = (1+t)*chord t/16 := by
    linear_combination (1+t)*chord t/16 * chord_sq c.ht
  rw [ht'] at h₁
  unfold firstTerm pc Ppart offset shift
  change _ ≤ L r t u v + (816 * τ r)/16 + opening r * _ + _ - _ - _ - _
  linarith only [h₁,h₂,h₃,hm',hm]

theorem second_le (hp : Ready p r) (hs : shape i j p = true)
    (c : Region i j alt t u v) (s : Bool) :
    secondTerm r p alt s t u v ≤ orient s (Qpart r t u v) := by
  obtain ⟨_,hb,hc,_⟩ := values hp hs c
  have hn : |-normal r| ≤ 1/16 := by rw [abs_neg]; exact normal_small r
  cases s
  · have h₁ := mult_err hn (by norm_num : |(1:ℝ)| ≤ 1) (estimate c.hu hb).2
    have h₂ := mult_err hn (by norm_num : |(1:ℝ)| ≤ 1) (estimate c.hv hc).2
    simp only [secondTerm,orient,Bool.false_eq_true,if_false,Qpart]
    change _ ≤ -(normal r * _ - _ - _)
    linarith only [h₁,h₂]
  · have h₁ := mult_err (normal_small r) (by norm_num : |(1:ℝ)| ≤ 1) (estimate c.hu hb).2
    have h₂ := mult_err (normal_small r) (by norm_num : |(1:ℝ)| ≤ 1) (estimate c.hv hc).2
    simp only [secondTerm,orient,if_true,Qpart]
    change _ ≤ normal r * _ - _ - _
    linarith only [h₁,h₂]

/-- The exceptional lowest anchor interval uses a closer tangent at zero. -/
def k (i : Fin 19) : ℕ := if i.val = 8 then 200 else 50
def l (i : Fin 19) : ℕ := if i.val = 8 then 170 else 45
def m (i : Fin 19) : ℕ := if i.val = 8 then 21 else 7

def D (i : Fin 19) (δ : ℝ) := 2*(l i : ℝ)*((k i:ℝ)*δ+m i)
def N (i : Fin 19) (δ : ℝ) := ((k i:ℝ)*δ+m i)^2+(l i:ℝ)^2*δ

theorem d_pos (i : Fin 19) {δ : ℝ} (h : 0 ≤ δ) : 0 < D i δ := by
  unfold D k l m
  split <;> positivity

theorem n_nonneg (i : Fin 19) {δ : ℝ} (h : 0 ≤ δ) : 0 ≤ N i δ := by
  unfold N
  positivity

theorem dir (i : Fin 19) {δ a b : ℝ} (hd : 0 ≤ δ)
    (hm : 0 ≤ D i δ*a + N i δ*(-b)) (hp : 0 ≤ D i δ*a + N i δ*b) :
    0 ≤ a - b*Real.sqrt δ ∧ 0 ≤ a + b*Real.sqrt δ := by
  have hcoef : D i δ*Real.sqrt δ ≤ N i δ := by
    unfold D N
    have hs := sq_nonneg ((k i:ℝ)*δ+m i-l i*Real.sqrt δ)
    rw [sub_sq,mul_pow,Real.sq_sqrt hd] at hs
    linarith only [hs]
  have ha : 0 ≤ D i δ*a := by linarith only [hm,hp]
  have ha' := nonneg_of_mul_nonneg_right ha (d_pos i hd)
  rcases le_total b 0 with hb|hb
  · refine ⟨sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg hb (Real.sqrt_nonneg _)).trans ha'),?_⟩
    apply nonneg_of_mul_nonneg_right _ (d_pos i hd)
    linarith only [hp,mul_le_mul_of_nonpos_left hcoef hb]
  · refine ⟨?_,add_nonneg ha' (mul_nonneg hb (Real.sqrt_nonneg _))⟩
    apply nonneg_of_mul_nonneg_right _ (d_pos i hd)
    linarith only [hm,mul_le_mul_of_nonneg_left hcoef hb]

def primary (i j : Fin 19) (p q : Trial) (alt : Bool) (t u v : ℝ) :=
  interp i j t (firstTerm i p alt t u v) (firstTerm j q alt t u v)
def secondary (i j : Fin 19) (p q : Trial) (alt s : Bool) (t u v : ℝ) :=
  interp i j t (secondTerm i p alt s t u v) (secondTerm j q alt s t u v)
def combined (i j : Fin 19) (p q : Trial) (alt s : Bool) (t u v : ℝ) :=
  D i (det u v t) * primary i j p q alt t u v +
    N i (det u v t) * secondary i j p q alt s t u v

theorem first_lower (hp : Ready p i) (hq : Ready q j)
    (hs : shape i j p = true) (ht : shape i j q = true) (c : Region i j alt t u v) :
    primary i j p q alt t u v ≤ interp i j t (Ppart i t u v 0) (Ppart j t u v 0) :=
  interp_mono c.hl c.hr (first_le hp hs c) (first_le hq ht c)

theorem extended (hp : Ready p i) (hq : Ready q j)
    (hs : shape i j p = true) (ht : shape i j q = true) (c : Region i j alt t u v) (s : Bool)
    (h : 0 ≤ combined i j p q alt s t u v) :
    0 ≤ D i (det u v t) * Pmix i j t u v 0 +
      N i (det u v t) * orient s (Qmix i j t u v 1) := by
  have hf := first_lower hp hq hs ht c
  have hg := interp_mono c.hl c.hr (second_le hp hs c s) (second_le hq ht c s)
  have h1 := h.trans (add_le_add (mul_le_mul_of_nonneg_left hf (d_pos i c.hd).le)
    (mul_le_mul_of_nonneg_left hg (n_nonneg i c.hd)))
  have h2 := div_nonneg h1 (sub_nonneg.mpr (c.hl.trans c.hr))
  cases s <;> simp only [Pmix,Qmix,blend,orient,Bool.false_eq_true,if_false,if_true,one_mul] <;>
    unfold interp at h2 <;> simp only [orient,Bool.false_eq_true,if_false,if_true] at h2 <;>
    exact h2.trans_eq (by ring)

def Zero (i j : Fin 19) :=
  ∀ x y z, Cell.Chart i j x y z → Poly.dot y ≤ 37/100 → 0 ≤ Poly.left i j x y z 0

def Both (i j : Fin 19) :=
  ∀ x y z, Cell.Chart i j x y z → Poly.dot y ≤ 37/100 →
    Cell.twoSigns (Poly.left i j x y z 0) (Poly.right i j x y z 1)
      (det (Poly.dot y) (Poly.dot z) (Poly.dot x))

theorem zero_of (hp : Ready p i) (hq : Ready q j)
    (hs : shape i j p = true) (ht : shape i j q = true)
    (h : ∀ alt t u v, Region i j alt t u v → 0 ≤ primary i j p q alt t u v) : Zero i j := by
  intro x y z c hy
  obtain ⟨alt,ha⟩ := regions c hy
  have hb := (h _ _ _ _ ha).trans (first_lower hp hq hs ht ha)
  have hc := div_nonneg hb (sub_nonneg.mpr (c.hl.trans c.hr))
  have he := mul_nonneg (pow_nonneg (mul_nonneg (mul_nonneg c.hx.le c.hy.le) c.hz.le) 3) hc
  rw [Poly.left,Poly.P_eq i c.hx c.hy c.hz,Poly.P_eq j c.hx c.hy c.hz]
  unfold interp at he
  unfold blend Poly.denom
  exact he.trans_eq (by ring)

theorem both_of (hp : Ready p i) (hq : Ready q j)
    (hs : shape i j p = true) (ht : shape i j q = true)
    (h : ∀ alt s t u v, Region i j alt t u v → 0 ≤ combined i j p q alt s t u v) :
    Both i j := by
  intro x y z c hy
  obtain ⟨alt,ha⟩ := regions c hy
  have hm := extended hp hq hs ht ha false (h _ _ _ _ _ ha)
  have hk := extended hp hq hs ht ha true (h _ _ _ _ _ ha)
  have ⟨hm',hk'⟩ := dir i c.hd hm hk
  have hpos : 0 ≤ Poly.denom x y z :=
    pow_nonneg (mul_nonneg (mul_nonneg c.hx.le c.hy.le) c.hz.le) 3
  apply (Cell.two_iff c.hd).mpr
  constructor
  · rw [sub_eq_add_neg,← neg_mul,show -Poly.right i j x y z 1 = Poly.right i j x y z (-1)
        from by simp [Poly.right],Poly.clearing i j c.hx c.hy c.hz]
    apply mul_nonneg hpos
    simpa only [Qmix,neg_mul,one_mul,sub_eq_add_neg] using hm'
  · rw [Poly.clearing i j c.hx c.hy c.hz]
    exact mul_nonneg hpos hk'

#print axioms zero_of
#print axioms both_of
end Thomson18.Marked.Special.Exterior

/-! Paired CAP.Bernstein comparison for the two remaining orientations.
The witness contains only the tree and the two integer multipliers on
each leaf. The determinant and the slack arrays are computed in Lean. -/
noncomputable section
namespace Thomson18.Marked.Special.Exterior
open Box12 Box12.Code Crossing CAP CAP.Bernstein

set_option maxHeartbeats 1900000
set_option maxRecDepth 20000

def tab (p : Patch) (x : R) := p.d.poly (Cache.inverse p x)

def total (D : Endpoint) (p : Trial) (alt : Bool) :=
  mixed D + Cache.correction D p.a p.b (p.endp alt)

def firstCode (D : Endpoint) (p : Trial) (alt : Bool) :=
  let x := R.onevar 0
  let y := R.onevar 1
  let z := R.onevar 2
  let c := p.endp alt
  total D p alt + R.divide (R.nat 816 * dyad D.tau) 16 +
    dyad D.opening * (tab p.b y*(z-x*y)+tab c z*(y-x*z)+
      tab p.a x*R.divide (R.nat 1-x^2) 8) -
    R.divide (p.a.eps+p.b.eps+c.eps) 16 +
    dyad D.charge * (R.nat 1-R.divide (R.nat D.common) 16) -
    R.nat 2*extRe D x y z - R.nat 2*extRe D x z y - p.cost.poly x - dyad D.charge

def signed (s : Bool) (a : R) := if s then a else -a

def secondCode (D : Endpoint) (p : Trial) (alt s : Bool) :=
  let x := R.onevar 0
  let y := R.onevar 1
  let z := R.onevar 2
  let c := p.endp alt
  signed s (dyad D.normal * d D * (tab p.b y+tab c z) -
    R.nat 2*extIm D x y z - R.nat 2*extIm D x z y) -
    R.divide (p.b.eps+c.eps) 16

variable {i j r : Fin 19} {p q : Trial} {alt : Bool} {t u v : ℝ}

theorem tab_val {P : Patch} (h : Good P i) (a : R) (x y z : ℝ) :
    (tab P a).val x y z = (point P (a.val x y z)).D := by
  have hd : 0 < P.d.d := Nat.blt_eq.mp (Bool.and_eq_true_iff.mp h.ok.2.2).2
  rw [tab,Uni.poly_val _ hd,Cache.inv_val h.ok _ _ _ _ (arg P (a.val x y z))
      (physical h.ok _).symm]
  rfl

theorem total_val (h : Ready p i) (alt : Bool) (x y z : ℝ) :
    (total (endpoint i) p alt).val x y z =
      minor i x y z (point p.a x) (point p.b y) (point (p.endp alt) z) := by
  rw [total,R.val_add,mixed_val]
  have he := Cache.sum_val h.first.ok h.low.ok (h.last alt).ok i (arg p.a x)
    (arg p.b y) (arg (p.endp alt) z)
  simp only [physical h.first.ok,physical h.low.ok,physical (h.last alt).ok] at he
  exact he

theorem signed_val (s : Bool) (a : R) (x y z : ℝ) :
    (signed s a).val x y z = orient s (a.val x y z) := by
  cases s
  · exact R.val_neg a x y z
  · rfl

theorem firstCode_val (h : Ready p i) (alt : Bool) (x y z : ℝ) :
    (firstCode (endpoint i) p alt).val x y z = firstTerm i p alt x y z := by
  simp only [firstCode,R.val_add,R.val_sub,R.val_mul,total_val h,dyad_val,
    R.val_div _ _ (by decide : 0 < 16),R.val_div _ _ (by decide : 0 < 8),
    tab_val h.first,tab_val h.low,tab_val (h.last alt),Patch.eps_val,re_val,
    Uni.poly_val _ h.costPos,R.val_pow,R.val_var,R.val_nat,Nat.cast_ofNat,Nat.cast_one]
  have hs : det (![x,y,z] 2) (![x,y,z] 1) (![x,y,z] 0) = det y z x := by
    change det z y x = det y z x
    unfold det
    ring
  simp only [hs]
  rfl

theorem secondCode_val (h : Ready p i) (alt s : Bool) (x y z : ℝ) :
    (secondCode (endpoint i) p alt s).val x y z = secondTerm i p alt s x y z := by
  simp only [secondCode,signed_val,R.val_div _ _ (by decide : 0 < 16),R.val_sub,
    R.val_mul,R.val_add,dyad_val,d_val,tab_val h.low,tab_val (h.last alt),
    Patch.eps_val,im_val,R.val_var,R.val_nat,Nat.cast_ofNat]
  have hs : det (![x,y,z] 2) (![x,y,z] 1) (![x,y,z] 0) = det y z x := by
    change det z y x = det y z x
    unfold det
    ring
  simp only [hs]
  rfl

def poly (i j : Fin 19) (p q : Trial) (alt : Bool) :=
  combine i j (firstCode (endpoint i) p alt) (firstCode (endpoint j) q alt)

def both (i j : Fin 19) (p q : Trial) (alt s : Bool) :=
  let δ := determinant (R.onevar 0) (R.onevar 1) (R.onevar 2)
  let u := R.nat (k i)*δ+R.nat (m i)
  let a := R.nat 2*R.nat (l i)*u
  let b := u^2 + R.nat (l i)^2*δ
  a * poly i j p q alt + b * combine i j (secondCode (endpoint i) p alt s)
    (secondCode (endpoint j) q alt s)

theorem poly_val (hp : Ready p i) (hq : Ready q j) (alt : Bool) (x y z : ℝ) :
    (poly i j p q alt).val x y z = primary i j p q alt x y z := by
  rw [poly,combine_val,firstCode_val hp,firstCode_val hq]
  rfl

theorem both_val (hp : Ready p i) (hq : Ready q j) (alt s : Bool) (x y z : ℝ) :
    (both i j p q alt s).val x y z = combined i j p q alt s x y z := by
  simp only [both,R.val_add,R.val_mul,R.val_nat,R.val_pow,determinant_val,R.val_var,
    Nat.cast_ofNat,poly_val hp hq,combine_val,secondCode_val hp,secondCode_val hq]
  rfl

def box (i j : Fin 19) (alt : Bool) (n : ℕ) : Params :=
  ⟨n,1984,1200,0,2^1820,(100+(endpoint i).knot).toNat,
    ((endpoint j).knot-(endpoint i).knot).toNat,100,100,
    0,137,100,100,(if alt then 185 else 0),(if alt then 187 else 137),
    (if alt then 0 else 100),(if alt then 500 else 100)⟩

def reject (a : R) := R.nat a.den *
  (-determinant (R.onevar 0) (R.onevar 1) (R.onevar 2))

def test (i j : Fin 19) (alt : Bool) (n : ℕ) (a : R) (g : Bern.Cut) :=
  let K := box i j alt n
  let b := reject a
  let X := payload K a
  let Y := payload K b
  a.agreesR K X a.den && b.agreesR K Y b.den && Bern.check K X Y g

theorem min_knot : ∀ i : Fin 19, -100 ≤ (endpoint i).knot := by decide +kernel

theorem positive {n : ℕ} {a : R} {g : Bern.Cut} (h : test i j alt n a g = true)
    (c : Region i j alt t u v) : 0 ≤ a.val t u v := by
  let K := box i j alt n
  let b := reject a
  simp only [test,Bool.and_eq_true] at h
  obtain ⟨⟨ha,hb⟩,hc⟩ := h
  have hg : b.val t u v ≤ 0 := by
    simp only [b,reject,R.val_mul,R.val_neg,R.val_nat,determinant_val,R.val_var]
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (neg_nonpos.mpr c.hd)
  rw [R.agreesR_sound b.pos hb] at hg
  have hg' : pEval K (payload K b) t u v ≤ 0 := by
    have hh := (div_le_iff₀ (show (0:ℝ) < b.den from by exact_mod_cast b.pos)).mp hg
    simpa only [zero_mul] using hh
  have hz : ((100+(endpoint i).knot).toNat:ℝ) = 100+(endpoint i).knot := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg (by linarith only [min_knot i]),
      Int.cast_add,Int.cast_ofNat]
  have h₁ := c.hl
  have h₂ := c.hr
  unfold t₀ at h₁ h₂
  have hle : (endpoint i).knot ≤ (endpoint j).knot := by
    exact_mod_cast (show ((endpoint i).knot:ℝ) ≤ (endpoint j).knot from by linarith only [h₁,h₂])
  have hw : (((endpoint j).knot-(endpoint i).knot).toNat:ℝ) =
      ((endpoint j).knot:ℝ)-(endpoint i).knot := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg (sub_nonneg.mpr hle),Int.cast_sub]
  rw [R.agreesR_sound a.pos ha]
  refine div_nonneg (Bern.check_sound _ _ _ _ hc t u v ?_ ?_ ?_ ?_ ?_ ?_ hg')
    (Nat.cast_nonneg _)
  · simp only [box,Nat.cast_ofNat,hz]
    linarith only [h₁]
  · simp only [box,Nat.cast_ofNat,hz,hw]
    linarith only [h₂]
  · norm_num [box]
    linarith only [c.hu.1]
  · norm_num [box]
    linarith only [c.small]
  · cases alt
    · norm_num [box]
      linarith only [c.hv.1]
    · have hm : 37/100 ≤ v := c.which
      norm_num [box]
      linarith only [hm]
  · cases alt
    · have hm : v ≤ 37/100 := c.which
      norm_num [box]
      linarith only [hm]
    · norm_num [box]
      linarith only [c.hv.2]

theorem checked_zero (hp : Ready p i) (hq : Ready q j)
    (hs : shape i j p = true) (ht : shape i j q = true)
    (h : ∀ alt, ∃ g, test i j alt 14 (poly i j p q alt) g = true) : Zero i j := by
  apply zero_of hp hq hs ht
  intro alt t u v c
  obtain ⟨g,hg⟩ := h alt
  exact (positive hg c).trans_eq (poly_val hp hq alt _ _ _)

theorem checked_both (hp : Ready p i) (hq : Ready q j)
    (hs : shape i j p = true) (ht : shape i j q = true)
    (h : ∀ alt s, ∃ g, test i j alt 16 (both i j p q alt s) g = true) : Both i j := by
  apply both_of hp hq hs ht
  intro alt s t u v c
  obtain ⟨g,hg⟩ := h alt s
  exact (positive hg c).trans_eq (both_val hp hq alt s _ _ _)

#print axioms checked_zero
#print axioms checked_both
end Thomson18.Marked.Special.Exterior
