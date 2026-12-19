import T18.LeafGram

/-! The guard checks for a six-degree price. Their output is the least
of the active Bernstein rows after the signed rounding adjustment. -/
namespace Thomson18.Leaf
open Finset CAP
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1200000
abbrev Key := Option Degree
def weight (a b c d e f : ℕ) : Key → ℤ
  | none => 2^30
  | some k => ((![a,b,c,d,e,f] k : ℕ) : ℤ) - 17179869184

theorem weight_at (a b c d e f : ℕ) :
    weight a b c d e f none = 2^30 ∧
    weight a b c d e f (some 0) = (a:ℤ)-17179869184 ∧
    weight a b c d e f (some 1) = (b:ℤ)-17179869184 ∧
    weight a b c d e f (some 2) = (c:ℤ)-17179869184 ∧
    weight a b c d e f (some 3) = (d:ℤ)-17179869184 ∧
    weight a b c d e f (some 4) = (e:ℤ)-17179869184 ∧
    weight a b c d e f (some 5) = (f:ℤ)-17179869184 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem abs_nat (x : ℕ) :
    |(x:ℤ)-17179869184| = (x:ℤ) + 2*(↑(17179869184 - x : ℕ) : ℤ) - 17179869184 := by
  rw [abs_eq_max_neg]
  omega

theorem neg_nat (x : ℕ) :
    min 0 ((x:ℤ)-17179869184) = -(↑(17179869184 - x : ℕ) : ℤ) := by omega

theorem loss_eq (a b c d e f : ℕ) :
    (∑ k : Degree, min 0 (weight a b c d e f (some k))) = -(negatives a b c d e f : ℤ) := by
  simp only [sum6, weight_at a b c d e f, negatives, s6_eq,
    Nat.cast_add, neg_nat, Nat.sub_eq]
  omega

theorem budget {a b c d e f : ℕ}
    (h : s6 a b c d e f + 2*(negatives a b c d e f) ≤ 119185342463) :
    ∑ k, |weight a b c d e f k| < 2^34 ∧ negatives a b c d e f ≤ 2^34 := by
  simp only [s6_eq, negatives, Nat.sub_eq, Fintype.sum_option, sum6, weight_at a b c d e f, abs_nat,
    abs_of_nonneg (show (0:ℤ) ≤ 2^30 by decide)] at h ⊢
  omega

theorem clear {a v : ℕ} (h : penalize a v < bad) : a = 0 :=
  let h₁ : a <<< 112 < bad := lt_of_le_of_lt (Nat.le_add_right _ v) h
  by
    rw [Nat.shiftLeft_eq] at h₁
    exact (let hx : a * 2^112 < (2:ℕ)^112 := h₁; by omega)

theorem clean {a v : ℕ} (h : penalize a v < bad) : penalize a v = v := by
  rw [clear h, penalize, Nat.add_eq, show Nat.shiftLeft 0 112 = 0 by decide, zero_add]

theorem flag_eq {flags shifted : ℕ} (h : flags - (shifted &&& flags) = 0) :
    shifted &&& flags = flags :=
  le_antisymm Nat.and_le_right (Nat.sub_eq_zero_iff_le.mp h)

theorem passed {x lo hi hint z f : ℕ}
    (h : Nat.shiftRight x 63 + (f - Nat.land z f) +
      (hi - 32 + (hint + 1 - (hi-lo)*14)) = 0) :
    (((lo < hi ∧ hi ≤ 32) ∧ hint < (hi-lo)*14) ∧ x < 9223372036854775808) ∧ Nat.land z f = f :=
  let hs : x >>> 63 = 0 := (show Nat.shiftRight x 63 = 0 by omega)
  let hx : x < 2^63 := (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)).mp
    ((Nat.shiftRight_eq_div_pow _ _).symm.trans hs)
  ⟨by omega, flag_eq (show f - Nat.land z f = 0 by omega)⟩

theorem slice_fast (A start count : ℕ) :
    Nat.land (Nat.shiftRight A (64 * start)) (mask (64 * count)) =
      slice A start count := by
  change (A >>> (64 * start)) &&& mask (64 * count) = _
  rw [mask_eq, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, slice]

theorem slot_slice (A start count hint : ℕ) (hh : hint < count) :
    slot 64 (slice A start count) hint = slot 64 A (hint + start) := by
  rw [slice, slot_mod 64 _ count hint hh, slot_div, add_comm]

def priceOffset : ℤ := 2^62 + 2^34

theorem tally_sound {A lo hi hint neg : ℕ} (hne : neg ≤ 2^34)
    (h : tally A lo hi hint neg < bad) :
    lo < hi ∧ hi ≤ 32 ∧ rowOK 448 (lo*14) ((hi-lo)*14) hint (A:ℤ) = true ∧
    (tally A lo hi hint neg : ℤ) - priceOffset =
      lower (A:ℤ) (lo*14) hint - neg := by
  simp only [tally, force, slice_fast, Nat.add_eq, Nat.mul_eq, Nat.sub_eq] at h ⊢
  exact
    let ⟨⟨⟨⟨hlo,hhi⟩,hh⟩,hx⟩,hm⟩ := passed (clear h)
    let ho : rowOK 448 (lo * 14) ((hi - lo) * 14) hint ↑A = true := by
      simp only [rowOK, minOK, Bool.and_eq_true, decide_eq_true_eq,
        Int.toNat_natCast, slot_slice _ _ _ _ hh, beq_iff_eq]
      exact ⟨by omega, ⟨hh, hx⟩, hm⟩
    ⟨hlo,hhi,ho,by simp only [clean h,priceOffset,lower,Int.toNat_natCast]; omega⟩

def reduce (a b c d e f lo hi hint z : ℕ) :=
  penalize ((s6 a b c d e f + 2*negatives a b c d e f) - 119185342463)
    (tally z lo hi hint (negatives a b c d e f))

theorem reduce_sound {z : ℕ} {a b c d e f lo hi hint : ℕ}
    (h : reduce a b c d e f lo hi hint z < bad) :
    let w := weight a b c d e f
    lo < hi ∧ hi ≤ 32 ∧ ∑ k, |w k| < 2^34 ∧
    rowOK 448 (lo*14) ((hi-lo)*14) hint z = true ∧
    (reduce a b c d e f lo hi hint z : ℤ) - priceOffset =
      lower z (lo*14) hint + ∑ k : Degree, min 0 (w (some k)) := by
  simp only [reduce] at h ⊢
  exact
    let hb := budget (Nat.sub_eq_zero_iff_le.mp (clear h))
    let ht := tally_sound hb.2 ((clean h).symm.trans_lt h)
    ⟨ht.1, ht.2.1, hb.1, ht.2.2.1, by rw [clean h, ht.2.2.2, loss_eq, sub_eq_add_neg]⟩

theorem force_cost (s A : ℕ) (f : ℕ → ℕ → ℕ) (p : ℕ → ℕ) :
    (frcN s fun z => penalize (p z) (frcN A (f z))) = penalize (p s) (f s A) := rfl

theorem amount_eq (W : ℕ → ℕ) (a b c d e f lo hi hint : ℕ) :
    amount W a b c d e f lo hi hint =
      reduce a b c d e f lo hi hint (lin W a b c d e f) :=
  force_cost (negatives a b c d e f) (lin W a b c d e f)
    (fun neg A => tally A lo hi hint neg)
    (fun neg => (s6 a b c d e f + 2*neg) - 119185342463)

theorem amount_sound {W : ℕ → ℕ} {a b c d e f lo hi hint : ℕ}
    (h : amount W a b c d e f lo hi hint < bad) :
    let w := weight a b c d e f
    let z := lin W a b c d e f
    lo < hi ∧ hi ≤ 32 ∧ ∑ k, |w k| < 2^34 ∧
    rowOK 448 (lo*14) ((hi-lo)*14) hint z = true ∧
    (amount W a b c d e f lo hi hint : ℤ) - priceOffset =
      lower z (lo*14) hint + ∑ k : Degree, min 0 (w (some k)) := by
  rw [amount_eq] at h ⊢
  exact reduce_sound h

end
end Thomson18.Leaf

