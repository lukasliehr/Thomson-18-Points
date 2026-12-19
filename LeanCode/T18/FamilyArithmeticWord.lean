import T18.FamilyArithmeticCore
import T18.FamilyArithmeticReplay

/-! A direct high-bit comparison with the proposed common price.
No row selection or per-class minimum hint needs to be trusted or stored. -/
noncomputable section
namespace Thomson18.Whole.Factor.FamilyArithmetic.Core
open CAP Finset
open FactorReplay (force S6)
set_option Elab.async false

def gate (c p : ℕ) (v : Fin 6 → ℕ) : Prop :=
  let x := p + FactorReplay.debit v
  let s := ones 64 192
  let flags := 2^63 * s
  S6 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) + 2*FactorReplay.debit v < 119185342464 ∧
  x < 2^63 ∧
  (FactorReplay.word 192 (col c) v + (2^63-x) * s) &&& flags = flags

theorem gate_of_ok {c p : ℕ} {v : Fin 6 → ℕ} (h : ok c p v = true) : gate c p v := by
  simp only [ok, force, Bool.and_eq_true_iff,Nat.blt_eq,Nat.beq_eq,Nat.land_eq,
    Nat.add_eq,Nat.mul_eq,Nat.sub_eq] at h
  exact h

theorem row_price {c p : ℕ} {v : Fin 6 → ℕ}
    (hc : c < 15) (h : ok c p v = true) {j : ℕ} (hj : j < 192) :
    (p:ℤ)-2^62 ≤
      Zonal.score (fun i => FactorReplay.weight v (some i))
        (fun i => Leaf.unpack (col c (i.val+1)) j) (Leaf.unpack (col c 0) j) :=
  let ⟨hb,hx,hm⟩ := gate_of_ok h
  let hw := (FactorReplay.budget v hb).1
  let ha : Leaf.Budget 192 (FactorReplay.coeff (col c)) (FactorReplay.weight v) :=
    ⟨fun _ hi k => Leaf.column_bound (col_ok hc k) hi, hw⟩
  let he := (FactorReplay.combined_field v (col_ok hc)).trans (Leaf.combined_eq ha)
  let hp := FactorReplay.word_eq 192 (col c) v ((Nat.cast_nonneg _).trans_eq he.symm)
  let hw' := (Nat.cast_injective (R := ℤ)) (hp.trans he)
  let hu := Leaf.flag_bound (Leaf.digit_bound ha) hx (hw' ▸ hm) j hj
  have hz : (↑(p+FactorReplay.debit v):ℤ) ≤
      2^62 + Leaf.dot (FactorReplay.coeff (col c)) (FactorReplay.weight v) j :=
    (Nat.cast_le.mpr hu).trans_eq (Leaf.digit_cast ha hj)
  by
    rw [Zonal.score, sum_add_distrib, FactorReplay.loss_eq]
    simp only [Nat.cast_add,Leaf.dot, Fintype.sum_option, FactorReplay.coeff,
      FactorReplay.lookup, FactorReplay.weight] at hz ⊢
    omega

theorem all_rows {c p : ℕ} {z : Fin 5 → ℤ} (hc : c < 15)
    (hz : FamilyArithmetic.wide z = true) (h : ok c p (FamilyArithmetic.extend z) = true) :
    FamilyRows c z ((p:ℤ)-2^62) :=
  fun s hs r =>
    have hlt : atRow s r < 192 :=
      let hr : r.val < 12 := r.isLt
      by unfold atRow; omega
    (row_price hc h hlt).trans_eq (score_eq hc hs r hz)

end Thomson18.Whole.Factor.FamilyArithmetic.Core

