import T18.MatrixTight
import T18.MatrixTarget
import T18.MatrixResidual

/-! # Two-sided factor comparison at the scales in the paper -/
namespace Thomson18.LocalMatrix
open CAP CAP.PSD Finset
noncomputable section

def Aint : Matrix (Fin 54) (Fin 54) ℤ := factor params cols
def Pint : Matrix (Fin 54) (Fin 54) ℤ := fun i j =>
  if i = j then (packedEntry i i : ℤ) - 34359738368 - 671
  else ((raw i j : ℤ) - 34359738368) / 2

theorem P_off (i j : Fin 54) (ne : i ≠ j) :
    gram params rows i j = 2 * Pint i j :=
  have he : raw i j % 2 = 0 :=
    Nat.eq_of_beq_eq_true ((Bool.or_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp (all_sound tight_check i j)).2).resolve_left
        (fun e => ne (Fin.ext (Nat.beq_eq.mp e))))
  have hraw : ((raw i j : ℤ) - 34359738368) =
      2 * (((raw i j : ℤ) - 34359738368) / 2) := by omega
  have hi : gram params rows i j = ((raw i j : ℤ) - 34359738368) :=
    have hentry : ∀ r c : ℕ, dataEntry params rows r c =
        (packedEntry r c : ℤ) - 34359738368 :=
      fun r c => (congrArg (fun z : ℕ => (z:ℤ) - 34359738368) (packedEntry_eq r c)).symm
    have hg : gram params rows i j =
        (if i = j then 2 * dataEntry params rows i i
        else if i < j then dataEntry params rows i j else dataEntry params rows j i) := rfl
    by
      rcases lt_or_gt_of_ne ne with h | h <;>
        simp [hg, ne, h, h.not_gt, raw, Nat.blt_eq, hentry]
  have hp : Pint i j = ((raw i j : ℤ) - 34359738368) / 2 := if_neg ne
  hi.trans (hraw.trans (congrArg (2 * ·) hp.symm))

theorem P_diag (i : Fin 54) : gram params rows i i = 2 * (Pint i i + 671) :=
  have hg : gram params rows i i = 2 * dataEntry params rows i i := if_pos rfl
  have he : dataEntry params rows i i = (packedEntry i i : ℤ) - 34359738368 :=
    (congrArg (fun z : ℕ => (z:ℤ) - 34359738368) (packedEntry_eq i i)).symm
  have hp : Pint i i = (packedEntry i i : ℤ) - 34359738368 - 671 := if_pos rfl
  by rw [hg, he, hp, sub_add_cancel]

theorem slot_square (i k : ℕ) :
    (sqSlot i k : ℤ) = ((triEnt 72 54 cols k (i-k) : ℤ) - 2^29) *
      ((triEnt 72 54 cols k (i-k) : ℤ) - 2^29) :=
  let n := triEnt 72 54 cols k (i-k)
  have hoff : slot 72 cols (offset k + (i-k)) = n := congrArg (fun z =>
    slot 72 cols (z + (i-k))) (offset_eq k)
  have hh : (((n - 536870912 + (536870912 - n) : ℕ) : ℤ)) = |(n:ℤ) - 2^29| := by
    rw [abs_eq_max_neg]
    omega
  have ha : sqSlot i k = (n - 536870912 + (536870912 - n)) *
      (n - 536870912 + (536870912 - n)) :=
    congrArg (fun a : ℕ => (a - 536870912 + (536870912 - a)) *
      (a - 536870912 + (536870912 - a))) hoff
  by rw [ha, Nat.cast_mul, hh, ← sq, sq_abs, sq]

theorem slots_sum (i n : ℕ) :
    (sumSlots i n : ℤ) = ∑ k ∈ range n, ((triEnt 72 54 cols k (i-k) : ℤ) - 2^29) *
      ((triEnt 72 54 cols k (i-k) : ℤ) - 2^29) := by
  induction n with
  | zero => simp [sumSlots]
  | succ n ih =>
    rw [show sumSlots i (n+1) = sumSlots i n + sqSlot i n from rfl,
      Nat.cast_add, ih, slot_square, sum_range_succ]

theorem slots_diagonal (i : Fin 54) :
    (sumSlots i (i.val+1) : ℤ) = ∑ k, Aint i k * Aint i k :=
  have hs : (sumSlots i (i.val+1) : ℤ) = lsum params cols i (i.val-i.val) := by
    simpa only [Nat.sub_self, lsum, zero_add, params] using slots_sum i (i.val+1)
  hs.trans (factor_sum params cols (le_refl i.val) i.isLt).symm


theorem diagonal_integer (i : Fin 54) :
    |(∑ k, Aint i k * Aint i k) - 2^25 * Pint i i| ≤ 3*2^27 :=
  let h := Bool.and_eq_true_iff.mp (every_sound diagOk 54 diag_check i i.2)
  have ha : 33554432 * packedEntry i i ≤
      sumSlots i (i.val+1) + 33554432 * (34359738368+671) + 402653184 :=
    Nat.le_of_ble_eq_true h.1
  have hb : sumSlots i (i.val+1) + 33554432 * (34359738368+671) ≤
      33554432 * packedEntry i i + 402653184 := Nat.le_of_ble_eq_true h.2
  have hp : Pint i i = (packedEntry i i : ℤ) - 34359738368 - 671 := if_pos rfl
  by
    rw [← slots_diagonal, hp, abs_le]
    constructor <;> omega

theorem comparison (i j : Fin 54) :
    |(∑ k, Aint i k * Aint j k) - 2^25 * Pint i j| ≤ 3*2^27 :=
  if eq : i = j then eq ▸ diagonal_integer i
  else
    have hu : |(2:ℤ)^24 * gram params rows i j - ∑ k, Aint i k * Aint j k| ≤ 2^28 :=
      (residual_of_check params rows cols packed).1 i j eq
    have he : (2:ℤ)^24 * gram params rows i j = 2^25 * Pint i j := by
      rw [P_off i j eq]
      ring
    calc
      _ = |(2:ℤ)^24 * gram params rows i j - ∑ k, Aint i k * Aint j k| := by
        rw [he, abs_sub_comm]
      _ ≤ (2:ℤ)^28 := hu
      _ ≤ _ := by norm_num

#print axioms comparison
end
end Thomson18.LocalMatrix

