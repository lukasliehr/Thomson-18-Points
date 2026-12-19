import T18.GlobalFactors
import T18.GraphBoundsShape
import T18.GraphBoundsBernBox
import T18.GraphBoundsRational

/-! Exact rational circuits in the three unit coordinates. -/
noncomputable section
namespace Thomson18.Crossing.Price.Code
open Finset CAP.Wsos
set_option maxHeartbeats 800000
set_option maxRecDepth 12000


def span : Kind → Bern.Span
  | .side => ⟨390,744⟩
  | .diagonal => ⟨350,641⟩
  | .inter | .ordinary => ⟨-1000,744⟩

theorem width_pos (p : Kind) : 0 < Bern.width (span p) := by cases p <;> decide +kernel

theorem to_span {p : Kind} {x : ℝ} (h : x ∈ interval p) : (span p).contains x := by
  cases p <;> norm_num [interval,hi,lo,span,Bern.Span.contains] at h ⊢ <;>
    constructor <;> linarith only [h.1,h.2]

structure Edge where
  t : R
  q : R

def Valid (p : Kind) (e : Edge) (x y z : ℝ) : Prop :=
  e.q.val x y z = scale p (e.t.val x y z)

def point (p : Kind) (s : R) : Edge :=
  ⟨R.divide (R.int (span p).l + R.int (Bern.width (span p))*s) 1000, R.nat 2*s-R.nat 1⟩

theorem point_value (p : Kind) (s : R) (x y z : ℝ) :
    (point p s).t.val x y z = Bern.arg (span p) (s.val x y z) := by
  simp only [point,R.val_div _ _ (by decide : 0 < 1000),R.val_add,R.val_int,R.val_mul,
    Nat.cast_ofNat,Bern.arg]

theorem point_valid (p : Kind) (s : R) (x y z : ℝ) : Valid p (point p s) x y z := by
  rw [Valid,point_value]
  cases p <;> norm_num [point,Bern.arg,Bern.width,span,lo,hi,scale] <;> ring

def total (n : ℕ) [NeZero n] (f : Fin n → R) := R.sum (fun i => f (Fin.ofNat n i)) n

theorem total_val (n : ℕ) [NeZero n] (f : Fin n → R) (x y z : ℝ) :
    (total n f).val x y z = ∑ i, (f i).val x y z := by
  rw [total,R.val_sum,← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun i _ => by simp [Fin.ofNat,Nat.mod_eq_of_lt i.isLt]

def dyad (a : ℤ) := R.divide (R.int a) (2^48)

theorem dyad_val (a : ℤ) (x y z : ℝ) : (dyad a).val x y z = (a:ℝ)/2^48 := by
  rw [dyad,R.val_div _ _ (by decide : 0 < 2^48),R.val_int,Nat.cast_pow,Nat.cast_ofNat]

def cheb (u : R) : ℕ → R
  | 0 => R.nat 1
  | 1 => u
  | n+2 => R.nat 2*u*cheb u (n+1)-cheb u n

theorem cheb_val (u : R) (x y z : ℝ) : ∀ n,
    (cheb u n).val x y z = tV (u.val x y z) n
  | 0 => by simp [cheb,tV]
  | 1 => by simp [cheb,tV]
  | n+2 => by rw [cheb,R.val_sub,R.val_mul,R.val_mul,R.val_nat,Nat.cast_ofNat,
      cheb_val u x y z (n+1),cheb_val u x y z n,tV]

def table (w : List ℤ) (u : R) := R.sum (fun n => dyad (w[n]?.getD 0) * cheb u n) w.length

theorem table_val (w : List ℤ) (u : R) (x y z : ℝ) :
    (table w u).val x y z = poly w (u.val x y z) := by
  simp only [table,R.val_sum,R.val_mul,dyad_val,cheb_val,poly]

def absTable (w : List ℤ) := R.sum (fun n => dyad |w[n]?.getD 0|) w.length

theorem absTable_val (w : List ℤ) (x y z : ℝ) :
    (absTable w).val x y z = mag w := by
  simp [absTable,R.val_sum,dyad_val,mag,abs_div]

def circle (u v t : R) : ℕ → R
  | 0 => R.nat 1
  | 1 => t-u*v
  | n+2 => R.nat 2*(t-u*v)*circle u v t (n+1) -
      (R.nat 1-u^2)*(R.nat 1-v^2)*circle u v t n

theorem circle_val (u v t : R) (x y z : ℝ) : ∀ n,
    (circle u v t n).val x y z = Zonal.Q n (u.val x y z) (v.val x y z) (t.val x y z)
  | 0 => by simp [circle,Zonal.Q]
  | 1 => by simp [circle,Zonal.Q]
  | n+2 => by simp only [circle,Zonal.Q_step,R.val_sub,R.val_mul,R.val_nat,Nat.cast_ofNat,
      Nat.cast_one,R.val_pow,circle_val u v t x y z n,circle_val u v t x y z (n+1)]

def leg (u : R) : ℕ → R
  | 0 => R.nat 1
  | 1 => u
  | n+2 => R.divide (R.nat (2*n+3)*u*leg u (n+1)-R.nat (n+1)*leg u n) (n+2)

theorem leg_val (u : R) (x y z : ℝ) : ∀ n, (leg u n).val x y z = Zonal.P n (u.val x y z)
  | 0 => by simp [leg,Zonal.P_zero]
  | 1 => by simp [leg,Zonal.P_first]
  | n+2 => by
    rw [leg,R.val_div _ _ (by omega)]
    simp only [R.val_sub,R.val_mul,R.val_nat,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,
      Nat.cast_one,leg_val u x y z (n+1),leg_val u x y z n,← Zonal.legendre_rec]
    exact mul_div_cancel_left₀ _ (show (n:ℝ) + 2 ≠ 0 by positivity)

end Thomson18.Crossing.Price.Code

