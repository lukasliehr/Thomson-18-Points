import T18.GraphBoundsMarkedFrozen

/-! A decomposition by angular sum. Keep the large signed substitutions
separate until their kernel equalities are available. -/
noncomputable section
namespace Thomson18.Marked.Special.Frozen
open CAP CAP.Bernstein Crossing Crossing.Separation.Poly

theorem neg_num (P : Params) (a : R) : num P (-a) = -num P a := by
  change Fast.ev (kpt P.V (Nat.succ P.n)) (.neg a.num) = _
  rw [Fast.ev]
  rfl

theorem sub_num (P : Params) (a b : R) :
    num P (a-b) = ((stretch a.den b.den:ℕ):ℤ)*num P a +
      ((stretch b.den a.den:ℕ):ℤ)*(-num P b) := by
  change num P (a + -b) = _
  rw [num_add,neg_num]
  rfl

end Thomson18.Marked.Special.Frozen
