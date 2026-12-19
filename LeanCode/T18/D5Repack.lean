import T18.FamilyArithmeticKronGram

/-! Reconstruct one bounded degree-five witness from a 40-bit-stride word.

The matrix comparison depends only on the low sixteen bits of each slot.
Those bits are biased by 32768. Undoing the bias modulo 65536 and packing
all 378 slots gives a valid two's-complement witness for every input n.
No equality with the archival witness is required by existential staging.
-/
noncomputable section
namespace Thomson18.Whole.Factor.FamilyArithmetic.Kron
open CAP CAP.Enum
set_option Elab.async false
set_option maxRecDepth 8192

def recode (n j : ℕ) := (slot 40 n j % 2^16 + 32768) % 65536

theorem recode_lt (n j : ℕ) : recode n j < 2^16 :=
  Nat.mod_lt _ (by decide : 0 < 65536)

def repack (n : ℕ) := packSum 16 378 (recode n)

theorem repack_lt (n : ℕ) : repack n < capacity 5 :=
  packSum_lt 16 378 (recode n) (fun j _ => recode_lt n j)

theorem encoded_repack (n : ℕ) : encoded (repack n) n = true :=
  (allBelow_iff _ 378).mpr fun j hj =>
    Nat.beq_eq.mpr ((slot_packSum 16 378 (recode n) (fun t _ => recode_lt n t) j hj).trans
      (slot16 (slot 40 n j)).symm)

/-- The existential degree-five staging test may use any proposed
expanded number and evaluate only its matrix comparison. -/
theorem exists_encoded (n : ℕ) : ∃ w, w < capacity 5 ∧ encoded w n = true :=
  ⟨repack n, repack_lt n, encoded_repack n⟩

#print axioms exists_encoded

end Thomson18.Whole.Factor.FamilyArithmetic.Kron
