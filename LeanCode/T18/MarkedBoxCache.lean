import T18.MarkedBoxApply
import T18.MarkedBoxMerge

/-! Reuse one three-variable table in physical coordinates.
Compute the degree-twelve correction separately and add its array to the
shared one at their common denominator. This keeps the Gram circuits out of
per-root evaluation and never stores the unrounded arrays. -/
namespace Thomson18.Marked.Box12.Cache
open CAP CAP.Bernstein Thomson18.Crossing Thomson18.Crossing.Bern
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 24000

def P : Params := ⟨12,1184,600,0,2^1070,0,1,0,1,0,1,0,1,0,1,0,1⟩
def base (p : Patch) := (p.lo+1000).toNat
def rect (p q s : Patch) : Params :=
  {P with c1 := base p, w1 := p.width, o1 := 1000, q1 := 1000,
          c2 := base q, w2 := q.width, o2 := 1000, q2 := 1000,
          c3 := base s, w3 := s.width, o3 := 1000, q3 := 1000}

def inverse (p : Patch) (u : R) := R.divide (R.nat 1000*u - R.int p.lo) p.width
def patchOK (p : Patch) := -1000 ≤ p.lo ∧ 0 < p.width ∧ p.present = true

theorem rect_coord {p : Patch} (hp : patchOK p) (x : ℝ) :
    ((1000:ℕ):ℝ) * p.coord x = base p + p.width*x - ((1000:ℕ):ℝ) := by
  have h : (base p:ℝ) = p.lo + (1000:ℝ) := by
    unfold base
    rw [← Int.cast_natCast,Int.toNat_of_nonneg (by linarith only [hp.1]),Int.cast_add,Int.cast_ofNat]
  rw [Patch.coord,h,Nat.cast_ofNat]
  ring

theorem inv_val {p : Patch} (hp : patchOK p) (u : R) (x y z t : ℝ)
    (h : u.val x y z = p.coord t) : (inverse p u).val x y z = t := by
  rw [inverse,R.val_div _ _ hp.2.1,R.val_sub,R.val_mul,R.val_nat,R.val_int,h,
    Patch.coord,Nat.cast_ofNat]
  have hw : (0:ℝ) < p.width := by exact_mod_cast hp.2.1
  apply (div_eq_iff hw.ne').mpr
  ring

def forcePair (D : Endpoint) (u v w d e : R) :=
  Code.fPoly D u * (e*(w-u*v)) + Code.fPoly D v * (d*(w-v*u))

def correction (D : Endpoint) (p q s : Patch) :=
  let u := R.onevar 0
  let v := R.onevar 1
  let w := R.onevar 2
  let x := inverse p u
  let y := inverse q v
  let z := inverse s w
  let d := p.d.poly x
  let e := q.d.poly y
  let f := s.d.poly z
  p.a.poly x + q.a.poly y + s.a.poly z -
    R.nat 2 * Code.absF D * (p.eps + q.eps + s.eps) -
    (forcePair D u v w d e + forcePair D u w v d f + forcePair D v w u e f)

theorem sum_val {p q s : Patch} (hp : patchOK p) (hq : patchOK q) (hs : patchOK s)
    (r : Fin 19) (x y z : ℝ) :
    Code.Mixed r (p.coord x) (q.coord y) (s.coord z) +
      (correction (endpoint r) p q s).val (p.coord x) (q.coord y) (s.coord z) =
      minor r (p.coord x) (q.coord y) (s.coord z) (p.sample x) (q.sample y) (s.sample z) := by
  have ex : (R.onevar 0).val (p.coord x) (q.coord y) (s.coord z) = p.coord x := by rw [R.val_var]; rfl
  have ey : (R.onevar 1).val (p.coord x) (q.coord y) (s.coord z) = q.coord y := by rw [R.val_var]; rfl
  have ez : (R.onevar 2).val (p.coord x) (q.coord y) (s.coord z) = s.coord z := by rw [R.val_var]; rfl
  have dx := inv_val hp (R.onevar 0) (p.coord x) (q.coord y) (s.coord z) x (by rw [R.val_var]; rfl)
  have dy := inv_val hq (R.onevar 1) (p.coord x) (q.coord y) (s.coord z) y (by rw [R.val_var]; rfl)
  have dz := inv_val hs (R.onevar 2) (p.coord x) (q.coord y) (s.coord z) z (by rw [R.val_var]; rfl)
  simp only [patchOK,Patch.present,Bool.and_eq_true,Nat.blt_eq] at hp hq hs
  simp only [correction,forcePair,R.val_add,R.val_sub,R.val_mul,R.val_nat,Nat.cast_ofNat,
    Code.absF_val,Code.fPoly_val,Uni.poly_val _ hp.2.2.1,Uni.poly_val _ hq.2.2.1,
    Uni.poly_val _ hs.2.2.1,Uni.poly_val _ hp.2.2.2,Uni.poly_val _ hq.2.2.2,
    Uni.poly_val _ hs.2.2.2,Patch.eps_val,dx,dy,dz,ex,ey,ez,Code.Mixed,minor,
    Patch.sample,Uni.ProofData.eval,cross]
  ring

def part (a : R) :=
  let e := a.num.unsigned (kpt P.V 13)
  Nat.sub (Nat.add e.1 (Separation.Poly.bias P)) e.2
def joined (X d : ℕ) (a : R) :=
  let j := stretch d a.den
  let k := stretch a.den d
  let b := Separation.Poly.bias P
  Nat.sub (Nat.add (Nat.add (Nat.mul j X) (Nat.mul k (part a))) b) (Nat.mul (Nat.add j k) b)
def compression (c : Tree.Cell) (d : ℕ) (a : R) : Compression :=
  ⟨c.width,c.bias,Nat.div (Nat.mul (Nat.mul d (stretch d a.den)) (1000^36)) (Bind.freq c),12⟩

def tied (X d : ℕ) (p q s : Patch) (a : R) (c : Tree.Cell) :=
  let Z := joined X d a
  let K := rect p q s
  let h := compression c d a
  a.agreesR P (part a) a.den &&
    Merge.check P X (part a) Z (stretch d a.den) (stretch a.den d) &&
    rootOk K Z && budget K h && dominates K h (rootX K Z) c.X

theorem transfer {X d : ℕ} {p q s : Patch} {a : R} {c : Tree.Cell}
    (hd : 0 < d) (h : tied X d p q s a c = true)
    (hp : patchOK p) (hq : patchOK q) (hs : patchOK s)
    {x y z : ℝ} (hx : Bind.inside x) (hy : Bind.inside y) (hz : Bind.inside z)
    (hbad : pEval P X (p.coord x) (q.coord y) (s.coord z) / d +
      a.val (p.coord x) (q.coord y) (s.coord z) < 0) :
    Bad (Tree.base c) c.X (fun i => 1 - Bind.point x y z i) (Bind.point x y z) true := by
  simp only [tied,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hr,hm⟩,ho⟩,hb⟩,ht⟩ := h
  rw [R.agreesR_sound a.pos hr,← R.stretch_val hd a.pos,← Merge.sound hm] at hbad
  have hpos : (0:ℝ) < (d:ℝ) * stretch d a.den := by
    exact mul_pos (by exact_mod_cast hd) (by exact_mod_cast stretch_pos d _ a.pos)
  have hn : pEval (rect p q s) (joined X d a) (p.coord x) (q.coord y) (s.coord z) < 0 := by
    rw [div_lt_iff₀ hpos,zero_mul] at hbad
    exact hbad
  have hg := root_bad (rect p q s) (joined X d a) ho _ _ _ x y z
    (rect_coord hp x) (rect_coord hq y) (rect_coord hs z) true hn.le (fun _ => hn)
  exact bad_slim (rootOk_eq _ _ ho).1 (capacity hb) ht
    (fun i => sub_nonneg.mpr (Bind.bounds hx hy hz i).2)
    (fun i => (Bind.bounds hx hy hz i).1) hg

theorem lower_bound {p q s : Patch} {r : Fin 19} {X d : ℕ} {c : Tree.Cell}
    (hd : 0 < d) (hM : ∀ u v w, Code.Mixed r u v w = pEval P X u v w / d)
    (hp : patchOK p) (hq : patchOK q) (hs : patchOK s)
    (hc : Tree.accepts c = true)
    (ht : tied X d p q s (correction (endpoint r) p q s) c = true)
    (hg : Bind.tied c (Bind.guard p q s) c.Y = true)
    {x y z : ℝ} (hx : Bind.inside x) (hy : Bind.inside y) (hz : Bind.inside z)
    (hdet : 0 ≤ det (p.coord x) (q.coord y) (s.coord z)) :
    0 ≤ minor r (p.coord x) (q.coord y) (s.coord z) (p.sample x) (q.sample y) (s.sample z) := by
  rw [← sum_val hp hq hs,hM]
  obtain ⟨⟨⟨hb,_⟩,_⟩,hv⟩ : ((budget (Tree.base c) (Tree.cfg c) = true ∧
      smallOk (Tree.base c) (Tree.cfg c) c.X = true) ∧ smallOk (Tree.base c) (Tree.cfg c) c.Y = true) ∧
      Bern.valid (slim (Tree.base c) (Tree.cfg c)) c.tree c.X c.Y = true := by
    simpa only [Tree.accepts,Bool.and_eq_true] using hc
  have hf := valid_safe _ (capacity hb).pre c.tree c.X c.Y hv
  apply le_of_not_gt
  intro hneg
  exact hf (fun i => 1 - Bind.point x y z i) (Bind.point x y z) (fun i => sub_nonneg.mpr (Bind.bounds hx hy hz i).2)
    (fun i => (Bind.bounds hx hy hz i).1)
    (transfer hd ht hp hq hs hx hy hz hneg)
    (Bind.transfer hg hx hy hz false (by rw [Bind.guard_val]; exact neg_nonpos.mpr hdet)
      (fun eq => nomatch eq))

#print axioms lower_bound
end
end Thomson18.Marked.Box12.Cache
