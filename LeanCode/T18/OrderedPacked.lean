import T18.GlobalV05
import CAP.Core.PackedLemmas

import CAP.Enum.ListSound

/-! Seven columns and 112 packed lanes at eight closed subintervals.
The sign test below includes the one-unit correction to the floor. -/
noncomputable section
namespace Thomson18.Ordered.Slots
open Finset CAP Matrix Zonal CAP.Enum

abbrev Order := Fin 6
abbrev Row := Fin 112
abbrev Factors := Order → Matrix (Fin 9) Label ℤ

def idx {n : ℕ} [NeZero n] (i : ℕ) : Fin n := ⟨i%n, Nat.mod_lt _ (NeZero.pos n)⟩

def reduce {R : Type} [AddCommMonoid R] (f : ℕ → R) (n : ℕ) : R :=
  Nat.rec (motive := fun _ => R) 0 (fun i s => s + f i) n

theorem reduce_spec {R : Type} [AddCommMonoid R] (f : ℕ → R) : ∀ n, reduce f n = ∑ j ∈ range n, f j
  | 0 => by simp [reduce]
  | n+1 => (congrArg (· + f n) (reduce_spec f n)).trans (sum_range_succ f n).symm

def add {R : Type} [AddCommMonoid R] {n : ℕ} [NeZero n] (f : Fin n → R) : R :=
  reduce (fun i => f (idx i)) n

theorem add_spec {R : Type} [AddCommMonoid R] {n : ℕ} [NeZero n] (f : Fin n → R) :
    add f = ∑ i, f i :=
  (reduce_spec (fun i => f (idx i)) n).trans
    ((Fin.sum_univ_eq_sum_range _ n).symm.trans
      (sum_congr rfl fun i _ => congrArg f (Fin.ext (Nat.mod_eq_of_lt i.isLt))))

def gram (F : Factors) (i j : Label) (k : Order) : ℤ :=
  add fun l : Fin 9 => F k l i * F k l j

theorem gram_spec (F : Factors) (i j : Label) :
    gram F i j = fun k => ((F k)ᵀ * F k) i j :=
  funext fun _ => add_spec _

def fits (c : ℕ) : Bool :=
  Nat.blt c (1 <<< (64*112)) &&
  Nat.beq (c &&& ((2^64-2^29) * ones 64 112)) 0

theorem fits_spec (c : ℕ) (h : fits c = true) :
    packSum 64 112 (slot 64 c) = c ∧ ∀ j, j < 112 → slot 64 c j < 2^29 :=
  let ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
  let e : packSum 64 112 (slot 64 c) = c :=
    packSum_slot 64 112 c (by simpa only [Nat.one_shiftLeft] using Nat.blt_eq.mp h1)
  ⟨e, slots_lt_of_and_hi 64 29 112 (slot 64 c) (by decide) (fun _ _ => slot_lt _ _ _)
    (by rw [e, ← ones_eq _ _ (by decide)]; exact Nat.eq_of_beq_eq_true h2)⟩

def val (c : ℕ) (j : Row) : ℤ := (slot 64 c j : ℤ) - 2^28

def mass (z : Order → ℤ) : ℕ := 2^30 + add fun i : Order => (z i).toNat

def off (z : Order → ℤ) (m : ℤ) : ℤ := 2^63 - m - (mass z : ℤ)*2^28

def lane (z : Order → ℤ) (m : ℤ) (p : Order → ℕ) (q j : ℕ) : ℕ :=
  (off z m).toNat + (2^30*slot 64 q j + ∑ i, (z i).toNat * slot 64 (p i) j)

def word (z : Order → ℤ) (m : ℤ) (p : Order → ℕ) (q : ℕ) : ℕ :=
  (off z m).toNat * ones 64 112 + (2^30*q + add fun i : Order => (z i).toNat * p i)

def check (z : Order → ℤ) (m : ℤ) (p : Order → ℕ) (q : ℕ) : Bool :=
  decide (0 ≤ off z m) &&
  Nat.blt ((off z m).toNat + mass z * 2^29) (1 <<< 64) &&
  Nat.beq (word z m p q &&& ((2^64-2^63) * ones 64 112)) (2^63 * ones 64 112)

theorem lane_lt {z : Order → ℤ} {m : ℤ} {p : Order → ℕ} {q j : ℕ}
    (hp : ∀ i, fits (p i) = true) (hq : fits q = true) (hj : j < 112)
    (hu : (off z m).toNat + mass z * 2^29 < 2^64) : lane z m p q j < 2^64 :=
  let he := sum_le_sum (s := univ) fun i _ =>
    Nat.mul_le_mul_left (z i).toNat ((fits_spec (p i) (hp i)).2 j hj).le
  let hb := Nat.mul_le_mul_left (2^30) ((fits_spec q hq).2 j hj).le
  (Nat.add_le_add_left (add_le_add hb he) (off z m).toNat).trans_lt
    (by simpa only [mass, add_spec, add_mul, sum_mul] using hu)

theorem word_eq {p : Order → ℕ} {q : ℕ} (hp : ∀ i, fits (p i) = true) (hq : fits q = true)
    (z : Order → ℤ) (m : ℤ) : packSum 64 112 (lane z m p q) = word z m p q := by
  unfold lane
  simp only [word, packSum_add, packSum_const 64 112 (off z m).toNat, packSum_mul, packSum_sum,
    (fits_spec q hq).1, (fits_spec (p _) (hp _)).1, add_spec, ones_eq 64 112 (by decide)]

theorem lane_score {z : Order → ℤ} (hz : ∀ i, 0 ≤ z i) {m : ℤ} (ho : 0 ≤ off z m)
    (p : Order → ℕ) (q : ℕ) (j : Row) :
    (lane z m p q j:ℤ) = 2^63 - m + score z (fun i => val (p i) j) (val q j) := by
  rw [lane, Nat.cast_add, Int.toNat_of_nonneg ho]
  simp only [ Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul,
    off, mass, add_spec, Nat.cast_sum, Int.toNat_of_nonneg (hz _),
    score, min_eq_left (hz _), add_zero, val, mul_sub, sum_sub_distrib, add_mul, sum_mul]
  ring

theorem sound {z : Order → ℤ} {m : ℤ} {p : Order → ℕ} {q : ℕ}
    (hz : ∀ i, 0 ≤ z i) (hp : ∀ i, fits (p i) = true) (hq : fits q = true)
    (h : check z m p q = true) (j : Row) :
    m ≤ score z (fun i => val (p i) j) (val q j) :=
  let ⟨hk,hb⟩ := Bool.and_eq_true_iff.mp h
  let ⟨ho,hu⟩ := Bool.and_eq_true_iff.mp hk
  let hs := slots_bounds_of_and_hi 64 63 112 (2^63) (lane z m p q)
    (by decide) (by decide)
    (fun _ hj => lane_lt hp hq hj (by simpa only [Nat.one_shiftLeft] using Nat.blt_eq.mp hu))
    (by rw [word_eq hp hq, ← ones_eq _ _ (by decide)]; exact Nat.eq_of_beq_eq_true hb)
    j j.isLt
  let he := lane_score hz (of_decide_eq_true ho) p q j
  by omega


def every {n : ℕ} [NeZero n] (f : Fin n → Bool) : Bool := allBelow (fun i => f (idx i)) n

theorem every_spec {n : ℕ} [NeZero n] {f : Fin n → Bool} (h : every f = true) (i : Fin n) :
    f i = true := by
  simpa only [idx, Nat.mod_eq_of_lt i.isLt] using (allBelow_iff _ _).mp h i.val i.isLt

end Thomson18.Ordered.Slots
