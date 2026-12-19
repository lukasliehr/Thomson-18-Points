import T18.HistogramCode

/-! Build the four fixed rational triple programs per record. The input is
a box, a packed numerator and denominator for its price, a determinant
polynomial and its nonnegativity comparison. -/
noncomputable section
namespace Thomson18.Histogram
open scoped RealInnerProductSpace Classical
open Finset CAP.Wsos CAP.ThreePoint Labelled DrawingCounts DrawingCounts.Triple Crossing

namespace Code
open DrawingCounts.Triple.Trial.Code (P value value_val coefficient coefficient_val
  maximum maximum_val zCode z_val)
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000

variable {r : Index} {a b c : Bool} {u v w : P} {x y z : ℝ}

def shareCode (r : Index) (a b c : Bool) (u : P) :=
  R.divide (value (rad r a).h u.q - coefficient (rad r a).ep -
    R.nat 2 * formCode r a a u u (R.nat 1) -
    R.nat 2 * zCode u.t (Prices.offers r).Z 1) 16 + payCode r a b c u

theorem share_val (b c : Bool) (hu : Valid a u x y z) :
    (shareCode r a b c u).val x y z = share r a b c (u.t.val x y z) := by
  simp only [shareCode,share,amount,term,R.val_div _ _ (by decide : 0 < 16),
    R.val_add,R.val_sub,R.val_mul,R.val_nat,form_val _ hu hu,z_val,
    value_val,coefficient_val,pay_val _ _ hu,Nat.cast_ofNat,Nat.cast_one,
    Int.cast_natCast, show u.q.val x y z = _ from hu]

def lossCode (r : Index) (a b : Bool) (u v : P) (w : R) :=
  (w-u.t*v.t)*value (rad r a).st u.q * value (rad r b).q v.q -
    maximum (rad r a).st * coefficient (rad r b).er

theorem loss_val (w : R) (hu : Valid a u x y z) (hv : Valid b v x y z) :
    (lossCode r a b u v w).val x y z =
      loss r a b (u.t.val x y z) (v.t.val x y z) (w.val x y z) := by
  simp only [lossCode,loss,fn,deriv,radius,R.val_mul,R.val_sub,
    value_val,coefficient_val,maximum_val,Int.cast_natCast,
    show u.q.val x y z = _ from hu, show v.q.val x y z = _ from hv]

def mixedCode (r : Index) (a b : Bool) (u v : P) (w : R) :=
  formCode r a b u v w - R.divide (lossCode r a b u v w + lossCode r b a v u w) 2

theorem mixed_val (w : R) (hu : Valid a u x y z) (hv : Valid b v x y z) :
    (mixedCode r a b u v w).val x y z =
      mixed r a b (u.t.val x y z) (v.t.val x y z) (w.val x y z) := by
  simp only [mixedCode,mixed,R.val_sub,R.val_add,R.val_div _ _ (by decide : 0 < 2),
    form_val _ hu hv,loss_val _ hu hv,loss_val _ hv hu,Nat.cast_ofNat]

def target (r : Index) :=
  coefficient (Prices.offers r).C - R.divide (R.nat (Prices.offers r).E) (Prices.offers r).D

theorem target_val (r : Index) (x y z : ℝ) :
    (target r).val x y z = Prices.floorVal (Prices.offers r) := by
  rw [target,Prices.floorVal,R.val_sub,coefficient_val,R.val_div _ _ (Prices.good r).1,
    R.val_nat,Int.cast_natCast]

def triple (r : Index) (a b c : Bool) (u v w : P) :=
  shareCode r a b c u + shareCode r b a c v + shareCode r c a b w -
    R.nat 2*(mixedCode r a b u v w.t + mixedCode r a c u w v.t + mixedCode r b c v w u.t) -
    target r

theorem triple_val (hu : Valid a u x y z) (hv : Valid b v x y z) (hw : Valid c w x y z) :
    (triple r a b c u v w).val x y z =
    estimate r a b c (u.t.val x y z) (v.t.val x y z) (w.t.val x y z)
      - Prices.floorVal (Prices.offers r) := by
  simp only [triple,estimate,R.val_sub,R.val_add,R.val_mul,R.val_nat,target_val,
    share_val _ _ hu,share_val _ _ hv,share_val _ _ hw,
    mixed_val _ hu hv,mixed_val _ hu hw,mixed_val _ hv hw,Nat.cast_ofNat]

def program (r : Index) (a b c : Bool) :=
  triple r a b c (point a (R.onevar 0)) (point b (R.onevar 1)) (point c (R.onevar 2))

theorem program_val (r : Index) (a b c : Bool) (x y z : ℝ) :
    (program r a b c).val x y z =
      estimate r a b c (Bern.arg (span a) x) (Bern.arg (span b) y)
        (Bern.arg (span c) z) - Prices.floorVal (Prices.offers r) :=
  have he := triple_val (r := r) (point_valid a (R.onevar 0) x y z)
    (point_valid b (R.onevar 1) x y z) (point_valid c (R.onevar 2) x y z)
  by rw [point_val,point_val,point_val,R.val_var,R.val_var,R.val_var] at he; exact he

theorem certified {P : CAP.Bernstein.Params} {A D s : ℕ} (hd : 0 < s)
    (h : (program r a b c).agreesR P A s = true)
    (hc : Bern.ConeOK P D s (span a) (span b) (span c))
    (hs : Bern.Sign P A D) : TripleCheck r a b c :=
  fun x hx y hy z hz he =>
    let ⟨hc',wx,wy,wz,ha⟩ := hc
    let ⟨hx',ex⟩ := Bern.Span.param wx (span_in hx)
    let ⟨hy',ey⟩ := Bern.Span.param wy (span_in hy)
    let ⟨hz',ez⟩ := Bern.Span.param wz (span_in hz)
    have hdet := Bern.negDet_le hc' ha
      (x := (span a).coord x) (y := (span b).coord y)
      (z := (span c).coord z) (by rw [ex,ey,ez]; exact he)
    have h₀ := div_nonneg (hs _ _ _ hx' hy' hz' hdet) (Nat.cast_nonneg (α := ℝ) s)
    have h₁ := h₀.trans_eq (R.agreesR_sound hd h _ _ _).symm
    sub_nonneg.mp (by simpa only [program_val,ex,ey,ez] using h₁)

end Code

end Thomson18.Histogram

