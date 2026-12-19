import T18.GraphBoundsPoint

/-! Gram coefficients and the rooted kernels in the rational circuit. -/
noncomputable section
namespace Thomson18.Crossing.Price.Code
open Finset CAP.Wsos
set_option maxHeartbeats 800000
set_option maxRecDepth 12000


def isum (f : ℕ → ℤ) : ℕ → ℤ := Nat.rec 0 fun n r => r + f n

theorem isum_eq (f : ℕ → ℤ) : ∀ n, isum f n = ∑ i ∈ range n, f i
  | 0 => (sum_range_zero _).symm
  | n+1 => (congrArg (· + f n) (isum_eq f n)).trans (sum_range_succ _ _).symm

def gramI {m n : ℕ} [NeZero n] (M : Matrix (Fin m) (Fin n) ℤ) (a b : Fin m) :=
  isum (fun c => M a (Fin.ofNat n c) * M b (Fin.ofNat n c)) n

def gramE {m n : ℕ} [NeZero n] (M : Matrix (Fin m) (Fin n) ℤ) (a b : Fin m) :=
  R.divide (R.int (gramI M a b)) (4^48)

theorem gramE_val {m n : ℕ} [NeZero n] (M : Matrix (Fin m) (Fin n) ℤ) (a b : Fin m)
    (x y z : ℝ) : (gramE M a b).val x y z = Labelled.gram M 48 a b :=
  have he : gramI M a b = ∑ c, M a c * M b c := by
    rw [gramI,isum_eq,← Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl fun c _ => by simp [Fin.ofNat,Nat.mod_eq_of_lt c.isLt]
  by
    rw [gramE,R.val_div _ _ (by decide : 0 < 4^48),R.val_int,he,Labelled.gram_entry]
    simp only [Int.cast_sum,Int.cast_mul,Nat.cast_pow,Nat.cast_ofNat]

def zone (i j : Label) (u : R) :=
  total 18 fun l => gramE (zmat l) i j * leg u (l.val+1)

theorem zone_val (i j : Label) (u : R) (x y z : ℝ) :
    (zone i j u).val x y z = zonalAt i j (u.val x y z) := by
  simp only [zone,zonalAt,total_val,R.val_mul,gramE_val,leg_val]

def feature (i j : Label) (k : Fin 11) (u : Edge) (b : Fin 13) :=
  if i = j then R.nat 0
  else if k.val + b.val < 11 then cheb u.t b.val
  else if k.val ≤ 5 ∧
      ((k.val + b.val = 11 ∧ kind i j = (if marked i then .side else .inter)) ∨
        (marked i = true ∧ k.val + b.val = 12 ∧ kind i j = .diagonal)) then
    if k.val = 0 then u.q else R.nat 1
  else R.nat 0

theorem feature_val {i j : Label} (k : Fin 11) {u : Edge} (b : Fin 13)
    {x y z : ℝ} (h : Valid (kind i j) u x y z) :
    (feature i j k u b).val x y z = row i j k (u.t.val x y z) b := by
  simp only [feature,row,slotVal,apply_ite (fun a : R => a.val x y z),
    R.val_nat,cheb_val,Nat.cast_zero,Nat.cast_one,show u.q.val x y z = _ from h]

def kernelCode (i j h : Label) (u v : Edge) (w : R) :=
  total 11 fun k =>
    (total 13 fun b => total 13 fun a =>
      feature i j k u a * gramE (factor (marked i) k) a b * feature i h k v b) *
        circle u.t v.t w k.val

theorem kernel_val {i j h : Label} {u v : Edge} (w : R) {x y z : ℝ}
    (hu : Valid (kind i j) u x y z) (hv : Valid (kind i h) v x y z) :
    (kernelCode i j h u v w).val x y z =
      kernel i j h (u.t.val x y z) (v.t.val x y z) (w.val x y z) := by
  simp only [kernelCode,kernel,term,total_val,R.val_mul,gramE_val,feature_val _ _ hu,
    feature_val _ _ hv,circle_val]

end Thomson18.Crossing.Price.Code

