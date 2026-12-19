import T18.GraphBoundsKernel

/-! Substitution of the same force, charge and share formulas in the
polynomial checker. Each equality is over real numbers. -/
noncomputable section
namespace Thomson18.Crossing.Price.Code
open Finset CAP.Wsos
set_option maxHeartbeats 800000
set_option maxRecDepth 12000


def chargeCode : Kind → R → R
  | .side,u =>
    let d := u - R.divide (R.nat 27) 40
    dyad 325190419464344 * (d + R.divide (R.nat 2500*d^2) 1577)
  | .diagonal,u =>
    -(dyad 325190419464344 * (R.divide (R.nat 213) 250 *
      (u - R.divide (R.nat 7) 20))) +
      dyad 282587826691480 * (u - R.divide (R.nat 9) 25)
  | _,_ => R.nat 0

theorem charge_val (p : Kind) (u : R) (x y z : ℝ) :
    (chargeCode p u).val x y z = charge p (u.val x y z) := by
  cases p <;> norm_num [chargeCode,charge,penalty,mu,sigma,dyad_val,R.val_div _ _ (by decide : 0 < 40),
    R.val_div _ _ (by decide : 0 < 1577),R.val_div _ _ (by decide : 0 < 250),
    R.val_div _ _ (by decide : 0 < 20),R.val_div _ _ (by decide : 0 < 25)] <;> ring

def portionCode (i j : Label) (u : Edge) :=
  table (ah (kind i j)) u.q - dyad (aep (kind i j)) -
    chargeCode (kind i j) u.t - kernelCode i j j u u (R.nat 1) -
    kernelCode j i i u u (R.nat 1) - R.nat 2 * zone i j u.t

theorem valid_flip {i j : Label} {u : Edge} {x y z : ℝ} (hu : Valid (kind i j) u x y z) :
    Valid (kind j i) u x y z := by rw [kind_symm j i]; exact hu

theorem portion_val {i j : Label} {u : Edge} {x y z : ℝ} (hu : Valid (kind i j) u x y z) :
    (portionCode i j u).val x y z = portion i j (u.t.val x y z) := by
  have hv := valid_flip hu
  simp only [portionCode,portion,radial,R.val_sub,R.val_mul,R.val_nat,
    table_val,dyad_val,charge_val,kernel_val _ hu hu,kernel_val _ hv hv,zone_val,
    Int.cast_natCast,Nat.cast_one,Nat.cast_ofNat,show u.q.val x y z = _ from hu]

def shared (A : R) (F : Tri → R) : Kind → Tri → R
  | .side, .SXX => R.divide (A-R.nat 2*F .SSD) 14
  | .diagonal, .DXX => R.divide (A-R.nat 2*F .SSD) 14
  | .inter, .XXY => R.divide (A-R.nat 2*F .SXX-F .DXX) 13
  | .ordinary, .YYY => R.divide (A-R.nat 4*F .XXY) 12
  | _, t => F t

theorem shared_val (A : R) (F : Tri → R) (p : Kind) (t : Tri) (x y z : ℝ) :
    (shared A F p t).val x y z = share (A.val x y z) (fun k => (F k).val x y z) p t := by
  cases p <;> cases t <;> simp only [shared,share,R.val_sub,R.val_mul,R.val_nat,Nat.cast_ofNat,
    R.val_div _ _ (by decide : 0 < 14),R.val_div _ _ (by decide : 0 < 13),
    R.val_div _ _ (by decide : 0 < 12)]

def offeredCode (i j k : Label) (u : Edge) :=
  shared (portionCode i j u) (fun t => table (free (kind i j) t) u.q) (kind i j) (typ i j k)

theorem offered_val {i j : Label} (k : Label) {u : Edge} {x y z : ℝ}
    (hu : Valid (kind i j) u x y z) :
    (offeredCode i j k u).val x y z = offered i j k (u.t.val x y z) := by
  simp only [offeredCode,offered,shared_val,portion_val hu,table_val,show u.q.val x y z = _ from hu]

def errorCode (i j k : Label) (u v : Edge) (w : R) :=
  (w-u.t*v.t)*table (forces (kind i j) (marked i)) u.q *table (aq (kind i k)) v.q -
    absTable (forces (kind i j) (marked i)) * dyad (aer (kind i k))

theorem error_val {i j k : Label} {u v : Edge} (w : R) {x y z : ℝ}
    (hu : Valid (kind i j) u x y z) (hv : Valid (kind i k) v x y z) :
    (errorCode i j k u v w).val x y z =
      approximate i j k (u.t.val x y z) (v.t.val x y z) (w.val x y z) := by
  simp only [errorCode,approximate,weight,actor,cube,err,R.val_sub,R.val_mul,
    dyad_val,Int.cast_natCast,table_val,absTable_val,
    show u.q.val x y z = _ from hu,show v.q.val x y z = _ from hv]

def upperCode (i j k : Label) (u v : Edge) (w : R) :=
  kernelCode i j k u v w - R.divide (errorCode i j k u v w + errorCode i k j v u w) 2

theorem upper_val {i j k : Label} {u v : Edge} (w : R) {x y z : ℝ}
    (hu : Valid (kind i j) u x y z) (hv : Valid (kind i k) v x y z) :
    (upperCode i j k u v w).val x y z =
      upper i j k (u.t.val x y z) (v.t.val x y z) (w.val x y z) := by
  simp only [upperCode,upper,R.val_sub,R.val_add,R.val_div _ _ (by decide : 0 < 2),
    kernel_val _ hu hv,error_val _ hu hv,error_val _ hv hu,Nat.cast_ofNat]

def tripleCode (i j k : Label) (u v w : Edge) :=
  offeredCode i j k u + offeredCode i k j v + offeredCode j k i w -
    R.nat 2 * (upperCode i j k u v w.t + upperCode j i k u w v.t +
      upperCode k i j v w u.t) - dyad (cost (typ i j k))

theorem triple_val {i j k : Label} {u v w : Edge} {x y z : ℝ}
    (hu : Valid (kind i j) u x y z) (hv : Valid (kind i k) v x y z)
    (hw : Valid (kind j k) w x y z) :
    (tripleCode i j k u v w).val x y z =
      test i j k (u.t.val x y z) (v.t.val x y z) (w.t.val x y z) - tripleCost i j k := by
  simp only [tripleCode,test,tripleCost,R.val_sub,R.val_add,R.val_mul,R.val_nat,
    offered_val _ hu,offered_val _ hv,offered_val _ hw,
    upper_val _ hu hv,upper_val _ (valid_flip hu) hw,upper_val _ (valid_flip hv) (valid_flip hw),
    dyad_val,Nat.cast_ofNat,Int.cast_natCast]

def program (i j k : Label) :=
  tripleCode i j k (point (kind i j) (R.onevar 0)) (point (kind i k) (R.onevar 1))
    (point (kind j k) (R.onevar 2))

theorem program_val (i j k : Label) (x y z : ℝ) :
    (program i j k).val x y z =
      test i j k (Bern.arg (span (kind i j)) x) (Bern.arg (span (kind i k)) y)
        (Bern.arg (span (kind j k)) z) - tripleCost i j k :=
  have he := triple_val (point_valid (kind i j) (R.onevar 0) x y z)
    (point_valid (kind i k) (R.onevar 1) x y z) (point_valid (kind j k) (R.onevar 2) x y z)
  by rw [point_value,point_value,point_value,R.val_var,R.val_var,R.val_var] at he; exact he

end Thomson18.Crossing.Price.Code

