import T18.FactorPair

/-! The packed minimum bounds every row, including the signed correction. -/
noncomputable section
namespace Thomson18.FactorReplay
open CAP Finset Leaf

theorem bound_sound {m A hint n : ℕ} (hn : n ≤ 2^34)
    (h : bound m A hint n < bad) :
    minOK A m hint = true ∧
      (bound m A hint n:ℤ) - priceOffset = (slot 64 A hint:ℤ) - 2^62 - n := by
  simp only [bound, force, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq,
    Nat.add_eq, Nat.mul_eq, Nat.sub_eq] at h ⊢
  split_ifs at h ⊢ with hit
  · exact ⟨by simpa only [minOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Nat.land_eq, show (2:ℕ)^63 = 9223372036854775808 by decide]
          using hit, by unfold priceOffset; omega⟩
  · exact False.elim (lt_irrefl bad h)

def contribution (m : ℕ) (cols : ℕ → ℕ) (v : Fin 6 → ℕ) (hint : ℕ) :=
  value m cols (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) hint

theorem contribution_eq (m : ℕ) (cols : ℕ → ℕ) (v : Fin 6 → ℕ) (hint : ℕ) :
    contribution m cols v hint =
    if S6 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) + 2*debit v < 119185342464 then
      bound m (word m cols v) hint (debit v) else bad :=
  if_congr (Iff.of_eq Nat.blt_eq) rfl rfl

theorem unpacked {m : ℕ} {f : ℕ → ℕ}
    (hf : ∀ j, j < m → f j < 2^63) {hint : ℕ}
    (h : minOK (packSum 64 m f) m hint = true) {j : ℕ} (hj : j < m) :
    slot 64 (packSum 64 m f) hint ≤ f j :=
  let ⟨hh,hb⟩ := minOK_sound hf h
  (slot_packSum 64 m f (fits hf) hint hh).trans_le (hb j hj)

theorem bound_all {m hint : ℕ} {cols : ℕ → ℕ} {v : Fin 6 → ℕ}
    (hc : ∀ k : Key, columnOK m (cols (lookup k)) = true)
    (h : contribution m cols v hint < bad)
    {j : ℕ} (hj : j < m) :
    (contribution m cols v hint : ℤ) - priceOffset ≤
      Zonal.score (fun i => weight v (some i))
        (fun i => unpack (cols (i.val+1)) j) (unpack (cols 0) j) := by
  rw [contribution_eq] at h ⊢
  split_ifs at h ⊢ with hh
  · exact
      let ⟨hw, hn⟩ := budget v hh
      let hb : Budget m (coeff cols) (weight v) :=
        ⟨fun _ hi k => column_bound (hc k) hi,hw⟩
      let he := (combined_field v hc).trans (combined_eq hb)
      let hp := word_eq m cols v ((Nat.cast_nonneg _).trans_eq he.symm)
      let hw' := (Nat.cast_injective (R := ℤ)) (hp.trans he)
      let ⟨hm,ht⟩ := bound_sound hn h
      let hu := unpacked (digit_bound hb) (hw' ▸ hm) hj
      let hz : (slot 64 (word m cols v) hint : ℤ) ≤ 2^62 + dot (coeff cols) (weight v) j :=
        (Nat.cast_le.mpr (hw'.symm ▸ hu)).trans_eq (digit_cast hb hj)
      ht.trans_le (by
        rw [Zonal.score, sum_add_distrib, loss_eq]
        simp only [dot, Fintype.sum_option,
          coeff, lookup, weight] at hz ⊢
        omega)
  · exact False.elim (lt_irrefl bad h)
end Thomson18.FactorReplay

