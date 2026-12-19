import T18.MarkedFamily

/-! Use the same physical force and unary polynomials at each occurrence.
The identities below are checked once per interval, outside the 165-root loop. -/
namespace Thomson18.Marked.Box12.Rapid
open CAP.Bernstein Thomson18.Crossing
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 30000

structure Wire where
  t : Uni.ProofData
  d : Uni.ProofData

def matched (D : Endpoint) (p : Patch) (w : Wire) :=
  let u := R.onevar 0
  let e := Cache.inverse p u
  Nat.blt 0 w.t.d && Nat.blt 0 w.d.d &&
    Uni.same 1400 (w.t.poly u) (p.a.poly e - R.nat 2 * Code.absF D * p.eps) &&
    Uni.same 1400 (w.d.poly u) (p.d.poly e)

theorem matched_val {r : Fin 19} {p : Patch} {w : Wire}
    (hp : Cache.patchOK p) (hm : matched (endpoint r) p w = true)
    (u : R) (x y z t : ℝ) (hu : u.val x y z = p.coord t) :
    (w.t.poly u).val x y z = (p.sample t).A - 2*B r*(p.sample t).ε ∧
    (w.d.poly u).val x y z = (p.sample t).D := by
  have hv := Cache.inv_val hp (R.onevar 0) (p.coord t) (p.coord t) (p.coord t) t
    (by rw [R.val_var]; rfl)
  simp only [Cache.patchOK,Patch.present,Bool.and_eq_true,Nat.blt_eq] at hp
  simp only [matched,Bool.and_eq_true,Nat.blt_eq] at hm
  obtain ⟨⟨⟨ht,hd⟩,ha⟩,hb⟩ := hm
  have hf := Uni.same_sound ha (p.coord t)
  have hg := Uni.same_sound hb (p.coord t)
  rw [Uni.poly_val _ ht,R.val_sub,R.val_mul,R.val_mul,R.val_nat,Nat.cast_ofNat,
    Code.absF_val,Patch.eps_val,Uni.poly_val _ hp.2.2.1,hv,R.val_var] at hf
  rw [Uni.poly_val _ hd,Uni.poly_val _ hp.2.2.2,hv,R.val_var] at hg
  rw [Uni.poly_val _ ht,Uni.poly_val _ hd,hu]
  exact ⟨hf,hg⟩

def crossTerm (u v w d e f g : R) := f * (e*(w-u*v)) + g * (d*(w-v*u))

def correction (m : Model) (a b c : Wire) :=
  let u := R.onevar 0
  let v := R.onevar 1
  let w := R.onevar 2
  let d := a.d.poly u
  let e := b.d.poly v
  let f := c.d.poly w
  let g := m.f.poly u
  let h := m.f.poly v
  let i := m.f.poly w
  a.t.poly u + b.t.poly v + c.t.poly w -
    (crossTerm u v w d e g h + crossTerm u w v d f g i + crossTerm v w u e f h i)

theorem correction_val {r : Fin 19} {m : Model} {p q s : Patch} {a b c : Wire}
    (hm : m.test (endpoint r) = true)
    (hp : Cache.patchOK p) (hq : Cache.patchOK q) (hs : Cache.patchOK s)
    (ha : matched (endpoint r) p a = true) (hb : matched (endpoint r) q b = true)
    (hc : matched (endpoint r) s c = true) (x y z : ℝ) :
    Code.Mixed r (p.coord x) (q.coord y) (s.coord z) +
      (correction m a b c).val (p.coord x) (q.coord y) (s.coord z) =
      minor r (p.coord x) (q.coord y) (s.coord z) (p.sample x) (q.sample y) (s.sample z) := by
  have ex : (R.onevar 0).val (p.coord x) (q.coord y) (s.coord z) = p.coord x := by rw [R.val_var]; rfl
  have ey : (R.onevar 1).val (p.coord x) (q.coord y) (s.coord z) = q.coord y := by rw [R.val_var]; rfl
  have ez : (R.onevar 2).val (p.coord x) (q.coord y) (s.coord z) = s.coord z := by rw [R.val_var]; rfl
  obtain ⟨tx,dx⟩ := matched_val hp ha _ _ _ _ _ ex
  obtain ⟨ty,dy⟩ := matched_val hq hb _ _ _ _ _ ey
  obtain ⟨tz,dz⟩ := matched_val hs hc _ _ _ _ _ ez
  have hf := fun t => (Model.values hm t (p.coord x) (q.coord y) (s.coord z)).1
  simp only [correction,crossTerm,R.val_add,R.val_sub,R.val_mul,tx,ty,tz,dx,dy,dz,
    hf,ex,ey,ez,Code.Mixed,minor,cross]
  ring

def generated (X d : ℕ) (p q s : Patch) (a : R) (g : Compact.Proposal) : Tree.Cell :=
  let c : Tree.Cell := ⟨g.width,g.bias,0,0,g.tree⟩
  let b := Bind.guard p q s
  let lo := Compact.narrow (Cache.rect p q s) (Cache.compression c d a) (Cache.joined X d a)
  let hi := Compact.narrow Bind.wide (Bind.compression c b) (Bind.payload c b)
  ⟨g.width,g.bias,lo,hi,g.tree⟩

/-- Small trees can compare two full-precision arrays at exactly the same
scale. This avoids both width conversions and both rounding comparisons. -/
def minusGram : R :=
  let x := R.onevar 0
  let y := R.onevar 1
  let z := R.onevar 2
  (-(R.nat 1 + R.nat 2*x*y*z - x^2 - y^2 - z^2))

theorem minusGram_val (x y z : ℝ) : minusGram.val x y z = -det x y z := by
  simp only [minusGram,R.val_neg,R.val_add,R.val_sub,R.val_pow,R.val_mul,R.val_nat,
    Nat.cast_one,Nat.cast_ofNat,R.val_var]
  rfl

def negInput (d : ℕ) :=
  let v := minusGram.num.unsigned (CAP.kpt Cache.P.V 13)
  Nat.sub (Nat.add (Nat.mul d v.1) (Separation.Poly.bias Cache.P)) (Nat.mul d v.2)

def total (d : ℕ) (a : R) := d * stretch d a.den

def full (X d : ℕ) (p q s : Patch) (a : R) (tree : Bern.Cut) :=
  a.agreesR Cache.P (Cache.part a) a.den &&
    Merge.check Cache.P X (Cache.part a) (Cache.joined X d a)
      (stretch d a.den) (stretch a.den d) &&
    minusGram.agreesR Cache.P (negInput (total d a)) (total d a) &&
    Bern.check (Cache.rect p q s) (Cache.joined X d a) (negInput (total d a)) tree

theorem full_sound {X d : ℕ} {p q s : Patch} {a : R} {t : Bern.Cut}
    (hd : 0 < d) (hp : Cache.patchOK p) (hq : Cache.patchOK q) (hs : Cache.patchOK s)
    (h : full X d p q s a t = true) {x y z : ℝ}
    (hx : Bind.inside x) (hy : Bind.inside y) (hz : Bind.inside z)
    (hdet : 0 ≤ det (p.coord x) (q.coord y) (s.coord z)) :
    0 ≤ pEval Cache.P X (p.coord x) (q.coord y) (s.coord z) / d +
      a.val (p.coord x) (q.coord y) (s.coord z) := by
  simp only [full,Bool.and_eq_true] at h
  obtain ⟨⟨⟨hr,hm⟩,hg⟩,ho⟩ := h
  have ht : 0 < total d a := Nat.mul_pos hd (stretch_pos _ _ a.pos)
  have hv : minusGram.val (p.coord x) (q.coord y) (s.coord z) ≤ 0 :=
    by rw [minusGram_val]; exact neg_nonpos.mpr hdet
  rw [R.agreesR_sound ht hg,div_le_iff₀ (by exact_mod_cast ht : (0:ℝ) < total d a),zero_mul] at hv
  rw [R.agreesR_sound a.pos hr,← R.stretch_val hd a.pos,← Merge.sound hm]
  apply div_nonneg _ (by positivity)
  exact Bern.check_sound _ _ _ _ ho _ _ _ (Run.span hp hx).1 (Run.span hp hx).2
    (Run.span hq hy).1 (Run.span hq hy).2 (Run.span hs hz).1 (Run.span hs hz).2 hv

def nodes : Bern.Cut → ℕ
  | .leaf _ _ => 1
  | .split _ l r => 1 + nodes l + nodes r

def compact (X d : ℕ) (p q s : Patch) (a : R) (g : Option Compact.Proposal) :=
  match g with
  | none => Run.plain X d p q s a
  | some t =>
    let c := generated X d p q s a t
    Tree.accepts c && Cache.tied X d p q s a c && Bind.tied c (Bind.guard p q s) c.Y

theorem compact_sound {X d : ℕ} {p q s : Patch} {a : R} {g : Option Compact.Proposal}
    (hd : 0 < d) (hp : Cache.patchOK p) (hq : Cache.patchOK q) (hs : Cache.patchOK s)
    (h : compact X d p q s a g = true) {x y z : ℝ}
    (hx : Bind.inside x) (hy : Bind.inside y) (hz : Bind.inside z)
    (hdet : 0 ≤ det (p.coord x) (q.coord y) (s.coord z)) :
    0 ≤ pEval Cache.P X (p.coord x) (q.coord y) (s.coord z) / d +
      a.val (p.coord x) (q.coord y) (s.coord z) := by
  cases g with
  | none => exact Run.plain_sound hd hp hq hs h hx hy hz
  | some t =>
    let c := generated X d p q s a t
    have hm : Tree.accepts c = true ∧ Cache.tied X d p q s a c = true ∧
        Bind.tied c (Bind.guard p q s) c.Y = true := by
      change (Tree.accepts c && Cache.tied X d p q s a c &&
        Bind.tied c (Bind.guard p q s) c.Y) = true at h
      simpa only [Bool.and_eq_true,and_assoc] using h
    obtain ⟨hc,ht,hg⟩ := hm
    have hpre := Bool.and_eq_true_iff.mp hc
    have hb := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hpre.1).1).1
    have safe := Bern.valid_safe _ (Bern.capacity hb).pre c.tree c.X c.Y hpre.2
    apply le_of_not_gt
    intro hneg
    exact safe (fun i => 1 - Bind.point x y z i) (Bind.point x y z)
      (fun i => sub_nonneg.mpr (Bind.bounds hx hy hz i).2)
      (fun i => (Bind.bounds hx hy hz i).1)
      (Cache.transfer hd ht hp hq hs hx hy hz hneg)
      (Bind.transfer hg hx hy hz false (by rw [Bind.guard_val]; exact neg_nonpos.mpr hdet)
        (fun eq => nomatch eq))

def direct (X d : ℕ) (p q s : Patch) (a : R) : Option Compact.Proposal → Bool
  | none => false
  | some t => Nat.ble (nodes t.tree) 35 && full X d p q s a t.tree

def core (X d : ℕ) (p q s : Patch) (a : R) (g : Option Compact.Proposal) :=
  direct X d p q s a g || compact X d p q s a g

theorem core_sound {X d : ℕ} {p q s : Patch} {a : R} {g : Option Compact.Proposal}
    (hd : 0 < d) (hp : Cache.patchOK p) (hq : Cache.patchOK q) (hs : Cache.patchOK s)
    (h : core X d p q s a g = true) {x y z : ℝ}
    (hx : Bind.inside x) (hy : Bind.inside y) (hz : Bind.inside z)
    (hdet : 0 ≤ det (p.coord x) (q.coord y) (s.coord z)) :
    0 ≤ pEval Cache.P X (p.coord x) (q.coord y) (s.coord z) / d +
      a.val (p.coord x) (q.coord y) (s.coord z) := by
  simp only [core,Bool.or_eq_true] at h
  rcases h with he|he
  · cases g with
    | none => simp [direct] at he
    | some t =>
      have hg : full X d p q s a t.tree = true := (Bool.and_eq_true_iff.mp he).2
      exact full_sound hd hp hq hs hg hx hy hz hdet
  · exact compact_sound hd hp hq hs he hx hy hz hdet

def test (X d : ℕ) (m : Model) (p : Fin 9 → Patch) (w : Fin 9 → Wire)
    (l : Family.Plans) (v : Family.Triple) : Bool :=
  let i := v.1
  let j := v.2.1
  let k := v.2.2
  if Run.possible (p i) (p j) (p k) then
    core X d (p i) (p j) (p k) (correction m (w i) (w j) (w k)) (Family.plan l i j k)
  else true

theorem finish {r : Fin 19} {X d : ℕ} {p : Fin 9 → Patch} {g : Fin 9 → Patch.Tests}
    {m : Model} {l : Family.Plans} {w : Fin 9 → Wire}
    (hd : 0 < d)
    (hM : ∀ u v w, Code.Mixed r u v w = pEval Cache.P X u v w / d)
    (h : Cover.grid p) (hp : ∀ i, Cache.patchOK (p i))
    (hm : m.test (endpoint r) = true)
    (ht : ∀ i, Patch.signs m (p i) (g i) = true)
    (hw : ∀ i, matched (endpoint r) (p i) (w i) = true)
    (ha : Family.triples.all (test X d m p w l) = true) :
    Cover.EndpointTest r := by
  intro u v t eu ev et hdet huv hvt
  obtain ⟨i,hi⟩ := Cover.select h eu
  obtain ⟨j,hj⟩ := Cover.select h ev
  obtain ⟨k,hk⟩ := Cover.select h et
  have hkj := Cover.mono hj hk hvt
  have hji := Cover.mono hi hj huv
  obtain ⟨x,hx,ex⟩ := Cover.coord h eu hi
  obtain ⟨y,hy,ey⟩ := Cover.coord h ev hj
  obtain ⟨z,hz,ez⟩ := Cover.coord h et hk
  have h₁ := Patch.valid hm (ht i) hx.1 hx.2
  have h₂ := Patch.valid hm (ht j) hy.1 hy.2
  have h₃ := Patch.valid hm (ht k) hz.1 hz.2
  have hc := List.all_eq_true.mp ha (i,j,k) (Family.listed hkj hji)
  have dt : 0 ≤ det ((p i).coord x) ((p j).coord y) ((p k).coord z) := by
    rw [ex,ey,ez]; exact hdet
  have ee : Interval ((p k).coord z) := by rw [ez]; exact et
  change (if Run.possible (p i) (p j) (p k) then
    core X d (p i) (p j) (p k) (correction m (w i) (w j) (w k)) (Family.plan l i j k)
    else true) = true at hc
  rw [if_pos (Run.feasible hx hy hz ee dt)] at hc
  have hv := core_sound hd (hp i) (hp j) (hp k) hc hx hy hz dt
  rw [← hM,correction_val hm (hp i) (hp j) (hp k) (hw i) (hw j) (hw k)] at hv
  rw [ex] at h₁
  rw [ey] at h₂
  rw [ez] at h₃
  rw [ex,ey,ez] at hv
  exact hv.trans (minor_le eu ev et hdet h₁ h₂ h₃)

#print axioms finish
end
end Thomson18.Marked.Box12.Rapid
