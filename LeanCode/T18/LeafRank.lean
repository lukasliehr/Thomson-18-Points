import T18.LeafGram

/-! Flexible row ranks. The original layout uses 25 rows.
Each degree may use any number of rows up to nine. The expansion
width in this module depends on the total number of rows. -/
namespace Thomson18.Leaf
open CAP Finset
noncomputable section

structure Layout where
  offset : Degree → ℕ
  rank : Degree → ℕ
  ranks : ∀ k, rank k ≤ 9

namespace Layout

def original : Layout := ⟨Leaf.offset, Leaf.rank, Leaf.ranks⟩
def thirty : Layout := ⟨![0,9,14,20,25,29], ![9,5,6,5,4,1], by decide +kernel⟩

variable (l : Layout)

def G (n : ℕ) (k : Degree) := biasedGram n (l.offset k) (l.rank k)

/-- The integer factor matrices read from the expanded rows. Rows beyond the rank are zero. -/
def F (n : ℕ) : Ordered.D6.Factors := fun k u i =>
  if u.val < l.rank k then val n (l.offset k + u.val) i else 0

theorem gram_F (n : ℕ) (k : Degree) (i j : Label) :
    Ordered.D6.gram (F l n) i j k =
      ∑ u ∈ range (l.rank k), val n (l.offset k + u) i * val n (l.offset k + u) j := by
  have h9 := l.ranks k
  have hf : (range 9).filter (fun u => u < l.rank k) = range (l.rank k) := by
    ext l
    simp only [mem_filter, mem_range]
    omega
  rw [← hf, sum_filter,
    ← Fin.sum_univ_eq_sum_range (fun u => if u < l.rank k then
      val n (l.offset k + u) i * val n (l.offset k + u) j else 0) 9]
  simp only [Ordered.D6.gram, Matrix.mul_apply, Matrix.transpose_apply, F]
  exact sum_congr rfl fun u _ => by split_ifs <;> simp

theorem getG (n : ℕ) (k : Degree) (i j : Label) :
    (slot 40 (G l n k) (i.val + 19*j.val) : ℤ) = 17179869184 + Ordered.D6.gram (F l n) i j k := by
  rw [G, biasedGram_eq, slot_mat (gramEntries_lt _ _ _ (l.ranks k)) i j i.isLt j.isLt,
    gramEntries_cast _ _ _ (l.ranks k) i j, gram_F]

theorem slot_diag (n : ℕ) (k : Degree) (i : Label) :
    (slot 40 (G l n k) (Nat.mul 20 i.val) : ℤ) = 17179869184 + Ordered.D6.gram (F l n) i i k :=
  (show Nat.mul 20 i.val = i.val+19*i.val from
    (show Nat.mul 20 i.val = 20*i.val from rfl).trans (by omega)).symm ▸ getG l n k i i

theorem diag_cast (n : ℕ) (k : Degree) :
    (diag (G l n k) : ℤ) = 18 * 17179869184 + ∑ i, Ordered.D6.gram (F l n) i i k := by
  rw [diag, addUp_eq, ← Fin.sum_univ_eq_sum_range]
  simp only [Nat.cast_sum, slot_diag, sum_add_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]

def traceAll (n : ℕ) := s6 (diag (G l n 0)) (diag (G l n 1)) (diag (G l n 2))
  (diag (G l n 3)) (diag (G l n 4)) (diag (G l n 5))

/-- The trace term of `Zonal.total`. -/
def traceZ (n : ℕ) : ℤ := ∑ k : Degree, ∑ i : Label, ((F l n k).transpose * F l n k) i i

theorem traceAll_cast (n : ℕ) :
    (traceAll l n : ℤ) = 108 * 17179869184 + traceZ l n := by
  have h : traceZ l n = ∑ k : Degree, ∑ i : Label, Ordered.D6.gram (F l n) i i k := rfl
  rw [h]
  simp only [traceAll, s6_eq, Nat.cast_add, diag_cast, sum6]
  ring



theorem original_G (n : ℕ) (k : Degree) : original.G n k = Leaf.G n k := rfl

end Layout
end
end Thomson18.Leaf
