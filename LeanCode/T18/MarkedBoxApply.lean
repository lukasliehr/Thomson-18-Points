import T18.MarkedBoxPanel
import T18.MarkedBoxBind

/-! End-to-end reduction on one physical product root. The same coordinate
appears in the force, unary table, determinant and mixed Gram terms. -/
namespace Thomson18.Marked.Box12.Bind
open Thomson18.Crossing
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 24000

def pair (D : Endpoint) (u v w d e : R) :=
  R.nat 2 * Code.root D u v w + Code.fPoly D u * (e*(w-u*v)) +
    Code.fPoly D v * (d*(w-v*u))

def lower (D : Endpoint) (p q s : Patch) :=
  let x := R.onevar 0
  let y := R.onevar 1
  let z := R.onevar 2
  let u := p.arg x
  let v := q.arg y
  let w := s.arg z
  let d := p.d.poly x
  let e := q.d.poly y
  let f := s.d.poly z
  p.a.poly x + q.a.poly y + s.a.poly z -
    R.nat 2 * Code.absF D * (p.eps + q.eps + s.eps) -
    (pair D u v w d e + pair D u w v d f + pair D v w u e f) - Code.fixed D

def guard (p q s : Patch) :=
  let u := p.arg (R.onevar 0)
  let v := q.arg (R.onevar 1)
  let w := s.arg (R.onevar 2)
  (-(R.nat 1+R.nat 2*u*v*w-u^2-v^2-w^2))

theorem lower_val {p q s : Patch} (hp : p.present = true)
    (hq : q.present = true) (hs : s.present = true) (r : Fin 19) (x y z : ℝ) :
    (lower (endpoint r) p q s).val x y z =
      minor r (p.coord x) (q.coord y) (s.coord z) (p.sample x) (q.sample y) (s.sample z) := by
  simp only [Patch.present,Bool.and_eq_true,Nat.blt_eq] at hp hq hs
  simp only [lower,pair,R.val_add,R.val_sub,R.val_mul,R.val_nat,Nat.cast_ofNat,
    Code.absF_val,Code.fixed_val,Code.root_val,Code.fPoly_val,
    Uni.poly_val _ hp.1,Uni.poly_val _ hq.1,Uni.poly_val _ hs.1,
    Uni.poly_val _ hp.2,Uni.poly_val _ hq.2,Uni.poly_val _ hs.2,
    Patch.arg_val,Patch.eps_val,R.val_var]
  rfl

theorem guard_val (p q s : Patch) (x y z : ℝ) :
    (guard p q s).val x y z = -det (p.coord x) (q.coord y) (s.coord z) := by
  simp only [guard,R.val_neg,R.val_add,R.val_sub,R.val_mul,R.val_pow,R.val_nat,
    Nat.cast_ofNat,Nat.cast_one,Patch.arg_val,R.val_var]
  rfl

theorem box {p q s : Patch} {m : Model} {r : Fin 19} (hm : m.test (endpoint r) = true)
    {gp gq gs : Patch.Tests} (hp : Patch.signs m p gp = true)
    (hq : Patch.signs m q gq = true) (hs : Patch.signs m s gs = true)
    {b : Tree.Cell} (hb : Tree.accepts b = true)
    (ha : tied b (lower (endpoint r) p q s) b.X = true)
    (hg : tied b (guard p q s) b.Y = true)
    {x y z : ℝ} (hx : inside x) (hy : inside y) (hz : inside z)
    (hu : Interval (p.coord x)) (hv : Interval (q.coord y)) (hw : Interval (s.coord z))
    (hd : 0 ≤ det (p.coord x) (q.coord y) (s.coord z)) :
    0 ≤ L r (p.coord x) (q.coord y) (s.coord z) := by
  have h₁ := Patch.valid hm hp hx.1 hx.2
  have h₂ := Patch.valid hm hq hy.1 hy.2
  have h₃ := Patch.valid hm hs hz.1 hz.2
  have hc := signed hb ha hg hx hy hz (by rw [guard_val]; exact neg_nonpos.mpr hd)
  simp only [Patch.signs,Bool.and_eq_true] at hp hq hs
  rw [lower_val hp.1.1.1.1.1 hq.1.1.1.1.1 hs.1.1.1.1.1] at hc
  exact hc.trans (minor_le hu hv hw hd h₁ h₂ h₃)

#print axioms box
end
end Thomson18.Marked.Box12.Bind
