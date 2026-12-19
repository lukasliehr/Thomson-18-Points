import T18.OrderedPacked

/-! For a negative multiplier z the shifted lane for its column is
the complement with respect to 2^29−1. Its decoded value is −p−1. -/

namespace Thomson18.Ordered.Slots
open Finset CAP Matrix Zonal CAP.Enum
noncomputable section

def complement (x : ℕ) := Nat.sub (Nat.mul (2^29-1) (ones 64 112)) x

theorem complement_slot {x : ℕ} (h : fits x = true) (i : Row) :
    slot 64 (complement x) i = 2^29-1-slot 64 x i :=
  let ⟨hx,hb⟩ := fits_spec x h
  let e := packSum_sub 64 112 (fun _ => 2^29-1) (slot 64 x)
    (fun j hj => Nat.le_sub_one_of_lt (hb j hj))
  have hh : packSum 64 112 (fun j => 2^29 - 1 - slot 64 x j) = complement x :=
    e.symm.trans (by rw [packSum_const,hx,← ones_eq 64 112 (by decide)]; rfl)
  hh ▸ slot_packSum 64 112 (fun j => 2^29 - 1 - slot 64 x j)
    (fun _ _ => lt_of_le_of_lt (Nat.sub_le _ _) (by decide)) i i.isLt

theorem complement_val {x : ℕ} (h : fits x = true) (i : Row) :
    val (complement x) i = -(val x i)-1 :=
  have hb := (fits_spec _ h).2 i i.isLt
  by simp only [val, complement_slot h]; omega

def select (z : ℤ) (x : ℕ) := if z < 0 then complement x else x

theorem select_eq (z : ℤ) {x : ℕ} (h : fits x = true) (i : Row) :
    |z| * val (select z x) i + min 0 |z| = z * val x i + min 0 z :=
  if e : z < 0 then
    by rw [min_eq_left (abs_nonneg z), select, if_pos e, complement_val h, min_eq_right e.le,
        abs_of_neg e]; ring
  else
    by rw [select, if_neg e, abs_of_nonneg (le_of_not_gt e)]

def signedCheck (z : Order → ℤ) (m : ℤ) (p : Order → ℕ) (q : ℕ) : Bool :=
  check (fun k => |z k|) m (fun k => select (z k) (p k)) q

theorem signed_sound {z : Order → ℤ} {m : ℤ} {p : Order → ℕ} {q : ℕ}
    (hp : ∀ i, fits (p i) = true) (hn : ∀ i, fits (complement (p i)) = true)
    (hq : fits q = true) (h : signedCheck z m p q = true) (j : Row) :
    m ≤ score z (fun i => val (p i) j) (val q j) :=
  have hsel : ∀ i, fits (select (z i) (p i)) = true := fun i =>
    if e : z i < 0 then by simpa only [select, if_pos e] using hn i
    else by simpa only [select, if_neg e] using hp i
  have hu := sound (fun i => abs_nonneg (z i)) hsel hq h j
  hu.trans_eq (congrArg (2^30 * val q j + ·) (sum_congr rfl fun i _ => select_eq _ (hp i) j))

end
end Thomson18.Ordered.Slots

