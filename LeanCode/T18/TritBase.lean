import T18.TritExtension
import T18.Prices

/-! The reserved reference 65535 means the zero-correction certificate
from histogram column zero. It is available on every feasible header. -/
noncomputable section
namespace Thomson18.Tiny.Extension
open CAP CAP.Enum Prices
set_option Elab.async false

theorem unadjusted {k : ℕ} (hk : k < 210) (h : feasible k = true) :
    Correction.Bound (columns 0) k 0 0 (weight (columns 0) k) := by
  intro t ht
  simpa only [Correction.offset,Int.cast_zero,zero_mul,add_zero,mul_zero] using
    histogram_bounds 0 hk h ht

def baseSlot (w : ℕ) :=
  let k := index (header w)
  (Nat.blt k 210 && feasible k) &&
  Correction.Span.passes k (0-first w) (0-second w) (weight (columns 0) k-val w)

def eitherSlot (A : Bank) (i w : ℕ) :=
  if Nat.beq i 65535 then baseSlot w else one A i w

def validPlus (A B : Bank) (links : ℕ) :=
  allBelow (fun k => eitherSlot A (slot 16 links k) (slot 76 B.data k)) B.size

theorem base_sound {w : ℕ} (h : baseSlot w = true) : SlotValid w := by
  obtain ⟨he,ht⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hk,hf⟩ := Bool.and_eq_true_iff.mp he
  intro _
  exact Correction.Span.transport (u := first w) (v := second w) (q := val w)
    (unadjusted (Nat.blt_eq.mp hk) hf) ht

theorem either_sound {A : Bank} {i w : ℕ} (old : Certified A) (h : eitherSlot A i w = true) :
    SlotValid w := by
  unfold eitherSlot at h
  split at h
  · exact base_sound h
  · exact inherit_slot old h

theorem certifiedPlus {A B : Bank} {links : ℕ} (old : Certified A)
    (h : validPlus A B links = true) : Certified B :=
  fun k hk => either_sound (i := slot 16 links k) old
    ((allBelow_iff (fun j => eitherSlot A (slot 16 links j) (slot 76 B.data j)) B.size).mp h k hk)

#print axioms unadjusted
#print axioms certifiedPlus
end Thomson18.Tiny.Extension
