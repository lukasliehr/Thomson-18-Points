import T18.DrawingCountCode
import T18.Histogram

/-! Exact rational polynomials on the unit cube. The substitutions for the
two classes agree with the gm count data, so the same affine coding and
determinant comparison apply. -/
noncomputable section
namespace Thomson18.Histogram
open scoped RealInnerProductSpace Classical
open Finset CAP.Wsos CAP.ThreePoint Labelled DrawingCounts DrawingCounts.Triple Crossing

namespace Code
open DrawingCounts.Triple.Trial.Code (P gramCode gram_val zCode z_val value value_val
  coefficient coefficient_val maximum maximum_val)
open Crossing.Price.Code (total_val cheb cheb_val circle circle_val)
set_option maxHeartbeats 1400000
set_option maxRecDepth 22000

def span (a : Bool) := Trial.Code.span .gm a
def point (a : Bool) (u : R) := Trial.Code.point .gm a u

theorem span_in {a : Bool} {u : ℝ} (h : u ∈ domain a) : (span a).contains u :=
  Trial.Code.span_in (r := .gm) (a := a) (by
    cases a <;> norm_num [domain,lo,hi,Trial.domain,Trial.hi,Trial.lo,Trial.cap] at h ⊢ <;> exact h)

theorem point_val (a : Bool) (u : R) (x y z : ℝ) :
    (point a u).t.val x y z = Bern.arg (span a) (u.val x y z) :=
  Trial.Code.point_val .gm a u x y z

def Valid (a : Bool) (u : P) (x y z : ℝ) : Prop :=
  u.q.val x y z = scale a (u.t.val x y z)

theorem point_valid (a : Bool) (u : R) (x y z : ℝ) : Valid a (point a u) x y z :=
  let he := Trial.Code.point_valid .gm a u x y z
  by cases a <;> norm_num [Valid,point,scale,lo,hi, Trial.Code.Valid,
    Trial.scale,Trial.hi,Trial.lo,Trial.cap] at he ⊢ <;> exact he

def active (r : Index) (k : Order) (a : Bool) (i : Slot) :=
  let B := row r k
  decide (i.val < B.dim ∧ (i.val < B.nc ↔ a = false))

def component (r : Index) (k : Order) (a : Bool) (u : P) (i : Slot) :=
  if active r k a i then cheb u.q (i.val - if a then (row r k).nc else 0)
  else R.nat 0

variable {r : Index} {a b c : Bool} {u v w : P} {x y z : ℝ}

theorem component_val (r : Index) (k : Order) (i : Slot) (h : Valid a u x y z) :
    (component r k a u i).val x y z = feat r k a (u.t.val x y z) i := by
  simp only [component,feat,active,decide_eq_true_eq,apply_ite (fun p : R => p.val x y z),
    R.val_nat,cheb_val,Nat.cast_zero,show u.q.val x y z = _ from h]

theorem inactive {k : Order} {i : Slot} (h : ¬ active r k a i = true) (x : ℝ) :
    feat r k a x i = 0 := by
  simp only [active,decide_eq_true_eq] at h
  simp only [feat,if_neg h]

def gramSum (r : Index) (k : Order) (a b : Bool) (u v : P) :=
  Price.Code.total 16 fun j =>
    if active r k b j then
      (Price.Code.total 16 fun i =>
        if active r k a i then component r k a u i * gramCode (factor r k) i j
        else R.nat 0) * component r k b v j
    else R.nat 0

theorem gramSum_val {k : Order} (hu : Valid a u x y z) (hv : Valid b v x y z) :
    (gramSum r k a b u v).val x y z =
      ∑ j, ∑ i, feat r k a (u.t.val x y z) i * root r k i j * feat r k b (v.t.val x y z) j := by
  rw [gramSum,total_val]
  exact sum_congr rfl fun j _ =>
    if hj : active r k b j = true then by
      rw [if_pos hj,R.val_mul,total_val,component_val _ _ _ hv,sum_mul]
      exact sum_congr rfl fun i _ =>
        if hi : active r k a i = true then by
          rw [if_pos hi,R.val_mul,component_val _ _ _ hu,gram_val]; rfl
        else by simp only [if_neg hi,inactive hi,R.val_nat,Nat.cast_zero,zero_mul]
    else by simp only [if_neg hj,inactive hj,mul_zero,sum_const_zero,R.val_nat,Nat.cast_zero]

def formCode (r : Index) (a b : Bool) (u v : P) (w : R) :=
  Price.Code.total 12 fun k => gramSum r k a b u v * circle u.t v.t w k.val

theorem form_val (w : R) (hu : Valid a u x y z) (hv : Valid b v x y z) :
    (formCode r a b u v w).val x y z =
      form r a b (u.t.val x y z) (v.t.val x y z) (w.val x y z) := by
  simp only [formCode,form,total_val,R.val_mul,gramSum_val hu hv,circle_val]

def powerTable (p : ℕ) (u : R) :=
  R.sum (fun k => R.int (CAP.UniPos.coefZG Prices.params p k) * u^k) (Prices.params.n+1)

theorem powerTable_val (p : ℕ) (u : R) (x y z : ℝ) :
    (powerTable p u).val x y z = CAP.UniPos.pEvalG Prices.params p (u.val x y z) := by
  simp only [powerTable,R.val_sum,R.val_mul,R.val_int,R.val_pow,CAP.UniPos.pEvalG]

def payCode (r : Index) (a b c : Bool) (u : P) :=
  let t := slots (Prices.columns r) a
  let p := if b then (if c then t.two else t.one) else (if c then t.one else t.zero)
  R.divide (powerTable p u.q) (2^49)

theorem pay_val (b c : Bool) (hu : Valid a u x y z) :
    (payCode r a b c u).val x y z = pay (Prices.columns r) a b c (u.t.val x y z) := by
  simp only [payCode,pay,R.val_div _ _ (by decide : 0 < 2^49),
    powerTable_val,Nat.cast_pow,Nat.cast_ofNat,show u.q.val x y z = _ from hu]
end Code

end Thomson18.Histogram

