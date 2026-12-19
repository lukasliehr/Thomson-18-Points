import T18.LeafGuard

/-! The catalog stores signed column sums modulo the
guarded word size. The bias in column zero cancels the six Gram offsets.
The resulting word fits strictly below the modulus. -/
namespace Thomson18.Leaf
open CAP Finset
noncomputable section

set_option exponentiation.threshold 30000
abbrev Coeff := ℕ → Key → ℤ
def M : ℕ := 2^28736

structure Catalog (W : ℕ → ℕ) (b : Coeff) : Prop where
  small : ∀ j, j < 448 → ∀ k, |b j k| ≤ 2^28
  base : (W 0:ℤ) ≡ combined 448 b (weight 0 0 0 0 0 0) [ZMOD M]
  columns : ∀ i : Degree, (W (i.val+1):ℤ) ≡ col 448 b (some i) [ZMOD M]

def linear (W : ℕ → ℕ) (a b c d e f : ℕ) : ℕ :=
  (W 0 + (a * W 1 + b * W 2)) +
    ((c * W 3 + d * W 4) + (e * W 5 + f * W 6))

theorem lin_eq (W : ℕ → ℕ) (a b c d e f : ℕ) :
    lin W a b c d e f = linear W a b c d e f % M :=
  show linear W a b c d e f &&& mask 28736 = _ from by
    rw [mask_eq, Nat.and_two_pow_sub_one_eq_mod]; rfl

theorem combined_lt {b : Coeff} {w : Key → ℤ} (h : Budget 448 b w) :
    packSum 64 448 (digit b w) < M :=
  (packSum_lt _ _ _ (fits (digit_bound h))).trans_le
    (Nat.pow_le_pow_right (by decide) (by decide : 64*448 ≤ 28736))

def increment (b : Coeff) (a a' c d e f : ℕ) : ℤ :=
  ((a:ℤ) * col 448 b (some 0) + (a':ℤ) * col 448 b (some 1)) +
    (((c:ℤ) * col 448 b (some 2) + (d:ℤ) * col 448 b (some 3)) +
     ((e:ℤ) * col 448 b (some 4) + (f:ℤ) * col 448 b (some 5)))

theorem increment_eq (B : Coeff) (a b c d e f : ℕ) :
    combined 448 B (weight 0 0 0 0 0 0) + increment B a b c d e f =
      combined 448 B (weight a b c d e f) := by
  simp only [increment, combined, Fintype.sum_option, sum6, weight_at a b c d e f, weight_at 0 0 0 0 0 0, Nat.cast_zero]
  ring

theorem linear_mod {W : ℕ → ℕ} {B : Coeff} (h : Catalog W B) (a b c d e f : ℕ) :
    (linear W a b c d e f : ℤ) ≡ combined 448 B (weight a b c d e f) [ZMOD M] := by
  rw [← increment_eq]
  simpa only [linear,increment,Nat.cast_add,Nat.cast_mul,add_assoc,
    show (0:Degree).val + 1 = 1 by rfl,
    show (1:Degree).val + 1 = 2 by rfl,
    show (2:Degree).val + 1 = 3 by rfl,
    show (3:Degree).val + 1 = 4 by rfl,
    show (4:Degree).val + 1 = 5 by rfl,
    show (5:Degree).val + 1 = 6 by rfl] using
    (h.base.add ((((h.columns 0).mul_left a).add ((h.columns 1).mul_left b)).add
      ((((h.columns 2).mul_left c).add ((h.columns 3).mul_left d)).add
       (((h.columns 4).mul_left e).add ((h.columns 5).mul_left f)))))

theorem lin_cast {W : ℕ → ℕ} {B : Coeff} (h : Catalog W B) (a b c d e f : ℕ)
    (hw : ∑ k, |weight a b c d e f k| < 2^34) :
    (lin W a b c d e f : ℤ) = combined 448 B (weight a b c d e f) :=
  let hb : Budget 448 B (weight a b c d e f) := ⟨h.small, hw⟩
  let hx := linear_mod h a b c d e f
  by
    rw [combined_eq hb] at hx
    exact (congrArg (Nat.cast : ℕ → ℤ) ((lin_eq W a b c d e f).trans
      ((show linear W a b c d e f % M = packSum 64 448 (digit B (weight a b c d e f)) % M
        from Int.natCast_modEq_iff.mp hx).trans (Nat.mod_eq_of_lt (combined_lt hb))))).trans
      (combined_eq hb).symm

end
end Thomson18.Leaf

