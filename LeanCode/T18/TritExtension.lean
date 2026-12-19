import T18.FactorTinyLookup
import T18.TritSpan

/-! One small reference per derived price. Exact copies reuse the
existing proof. Other slots check only a quadratic price difference. -/
noncomputable section
namespace Thomson18.Tiny.Extension
open CAP CAP.Enum
set_option Elab.async false
set_option maxHeartbeats 160000

def header (w : ℕ) := label w / 703
def first (w : ℕ) : ℤ := ((label w % 703 / 19 : ℕ):ℤ)-18
def second (w : ℕ) : ℤ := ((label w % 19 : ℕ):ℤ)-9
def val (w : ℕ) := cost (priceWord w)

def supports (v w : ℕ) :=
  if Nat.beq v w then true else
    (Nat.blt 0 v && Nat.beq (header v) (header w)) &&
    Correction.Span.passes (index (header w)) (first v-first w) (second v-second w) (val v-val w)

def one (A : Bank) (i w : ℕ) :=
  if Nat.beq w 0 then true else
    Nat.blt i A.size && supports (slot 76 A.data i) w

def valid (A B : Bank) (links : ℕ) :=
  allBelow (fun k => one A (slot 16 links k) (slot 76 B.data k)) B.size

theorem inherit_price {v w : ℕ} (hv : SlotValid v) (hs : supports v w = true) :
    SlotValid w := by
  unfold supports at hs
  split at hs
  · rename_i eq
    exact Nat.beq_eq.mp eq ▸ hv
  · obtain ⟨h,pass⟩ := Bool.and_eq_true_iff.mp hs
    obtain ⟨pos,same⟩ := Bool.and_eq_true_iff.mp h
    have old : Correction.Bound (Prices.columns 0) (index (header v))
        (first v) (second v) (val v) := hv (Nat.blt_eq.mp pos)
    rw [Nat.beq_eq.mp same] at old
    intro _
    exact Correction.Span.transport (u := first w) (v := second w) (q := val w) old pass

theorem inherit_slot {A : Bank} {i w : ℕ} (old : Certified A) (h : one A i w = true) :
    SlotValid w := by
  unfold one at h
  split at h
  · rename_i eq
    intro hw
    exact (hw.ne' (Nat.beq_eq.mp eq)).elim
  · obtain ⟨hi,hs⟩ := Bool.and_eq_true_iff.mp h
    exact inherit_price (old i (Nat.blt_eq.mp hi)) hs

theorem certified {A B : Bank} {links : ℕ} (old : Certified A) (h : valid A B links = true) :
    Certified B :=
  fun k hk => inherit_slot (i := slot 16 links k) old
    ((allBelow_iff (fun j => one A (slot 16 links j) (slot 76 B.data j)) B.size).mp h k hk)

#print axioms certified
end Thomson18.Tiny.Extension
