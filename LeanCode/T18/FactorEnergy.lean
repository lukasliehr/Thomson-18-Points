import T18.FactorBound
import T18.FactorClasses
import T18.FactorTable

/-! Signed trace and pairwise correction verified against the actual V05 threshold. -/
noncomputable section
namespace Thomson18.FactorReplay
open CAP Queue Finset Zonal
open Whole.Factor (products)
set_option maxHeartbeats 90000

def part (a s hints n : ℕ) :=
  pair a s hints (G n 0) (G n 1) (G n 2) (G n 3) (G n 4) (G n 5)

def prices (a s hints n : ℕ) (i j : Label) : ℤ :=
  (part a s hints n i j : ℤ) - priceOffset

theorem sum_spec (p : Label → Label → ℕ) : sum p = pairs p := by
  simp only [sum, addUp_eq, ← Fin.sum_univ_eq_sum_range, Nat.blt_eq, pairs]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    by simp only [vertex, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt, Fin.lt_def]

theorem entry_le (p : Label → Label → ℕ) (i j : Label) (h : i < j) : p i j ≤ sum p :=
  let f := fun i j => if i < j then p i j else 0
  calc
    _ = f i j := (if_pos h).symm
    _ ≤ ∑ k, f i k := single_le_sum (f := f i) (fun _ _ => Nat.zero_le _) (mem_univ j)
    _ ≤ pairs p := single_le_sum (f := fun l => ∑ k, f l k) (fun _ _ => Nat.zero_le _) (mem_univ i)
    _ = _ := (sum_spec p).symm

theorem pairs_count : pairs (fun _ _ => (1:ℤ)) = 153 :=
  let e : sum (fun _ _ => (1:ℕ)) = 153 := by decide +kernel
  let hs := congrArg (Nat.cast : ℕ → ℤ) ((sum_spec _).symm.trans e)
  by simpa only [pairs, Nat.cast_sum, apply_ite Nat.cast, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat] using hs

theorem pairs_price (p : Label → Label → ℕ) :
    pairs (fun i j => (p i j:ℤ) - priceOffset) = (sum p : ℤ) - 153*priceOffset := by
  rw [sum_spec, ← pairs_count]
  simp only [pairs, Nat.cast_sum, sum_mul, ← sum_sub_distrib, apply_ite Nat.cast,
    Nat.cast_zero, ite_mul, one_mul, zero_mul, ite_sub_ite, sub_zero]

theorem unpack_accept (z tr : ℕ) (t : ℤ) (he : (tr:ℤ) = 108*17179869184+t)
    (ha : totalOK z tr = true) :
    accept ((z:ℤ) - 153 * priceOffset - 2^26 * t) := by
  have h := (Bool.and_eq_true_iff.mp ha).2
  simp only [Nat.blt_eq, Nat.mul_eq, Nat.sub_eq, Nat.add_eq, Nat.shiftRight_eq,
    Nat.shiftRight_eq_div_pow] at h
  unfold accept priceOffset
  omega

theorem force_all (p : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ)
    (a b c d e f : ℕ) :
    (frcN a fun x => frcN b fun y => frcN c fun z => frcN d fun t =>
      frcN e fun u => frcN f fun v =>
        frcN (p x y z t u v) fun w =>
          totalOK w (S6 (diag x) (diag y) (diag z) (diag t) (diag u) (diag v))) =
      totalOK (p a b c d e f) (S6 (diag a) (diag b) (diag c) (diag d) (diag e) (diag f)) := by
  simp only [force]

theorem recode (a s hints n : ℕ) :
    numerical a s hints n = totalOK (sum (part a s hints n)) (traceAll n) :=
  force_all (fun u v w x y z => sum (pair a s hints u v w x y z))
    (G n 0) (G n 1) (G n 2) (G n 3) (G n 4) (G n 5)

theorem corrected (p : Label → Label → ℕ) (n : ℕ)
    (h : totalOK (sum p) (traceAll n) = true) :
    accept (total (F n) (fun i j => (p i j:ℤ) - priceOffset)) := by
  rw [total,pairs_price]
  exact unpack_accept _ _ _ (traceAll_cast n) h

theorem total_sound {a s hints n : ℕ} (h : numerical a s hints n = true) :
    (∀ i j, i < j → part a s hints n i j < bad) ∧
    accept (total (F n) (prices a s hints n)) :=
  let e := (recode a s hints n).symm.trans h
  ⟨fun i j hij => (entry_le (part a s hints n) i j hij).trans_lt
    (Nat.blt_eq.mp (Bool.and_eq_true_iff.mp e).1), corrected _ _ e⟩

end Thomson18.FactorReplay

