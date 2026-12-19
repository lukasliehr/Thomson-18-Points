import T18.OrderedRowsKernel
import T18.OrderedRowsCast
import CAP.Core.PackedLemmas
import CAP.Enum.ListSound

/-! C11. Soundness of the row-table checker of `T18/OrderedRowsKernel.lean`:
`tableOK T lo hi = true` gives `D6.Rows` for each of the 32 segments. -/
namespace Thomson18.Ordered.Fast
open CAP CAP.Enum
set_option maxHeartbeats 4000000

theorem frc_eq {α : Type} (v : ℕ) (F : ℕ → α) : frc v F = F v := rfl

/-- The entry in lane `n` of a column. -/
def val (c n : ℕ) : ℤ := (slot 64 c n : ℤ) - 2^28

def Tab.col (T : Tab) : ℕ → ℕ
  | 0 => T.c1
  | 1 => T.c2
  | 2 => T.c3
  | 3 => T.c4
  | 4 => T.c5
  | _ => T.c6

def Tab.q (T : Tab) (s : ℕ) : D6.J → ℤ := fun j => val T.c0 (14 * s + j.val)
def Tab.p (T : Tab) (s : ℕ) : D6.J → D6.Degree → ℤ :=
  fun j i => val (T.col i.val) (14 * s + j.val)

theorem knot_cast (lo hi s : ℕ) :
    ((knot lo hi s : ℕ) : ℤ) = ((32 - s : ℕ) : ℤ) * lo + (s : ℤ) * hi := by
  simp only [knot, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]; push_cast; ring

theorem test_sound {p den off pos neg : ℕ} (hoff : off = 268435456 * den)
    (h : test p den off pos neg = true) :
    ((p : ℤ) - 2^28) * den ≤ 2^26 * ((pos : ℤ) - neg) ∧
      2^26 * ((pos : ℤ) - neg) ≤ ((p : ℤ) - 2^28 + 1) * den := by
  simp only [test, Bool.and_eq_true, Nat.ble_eq, Nat.add_eq, Nat.mul_eq] at h
  obtain ⟨h1, h2⟩ := h
  subst hoff
  have h1' := (Nat.cast_le (α := ℤ)).2 h1
  have h2' := (Nat.cast_le (α := ℤ)).2 h2
  push_cast at h1' h2'
  constructor <;> nlinarith

theorem row_sound {T : Tab} {a b n j : ℕ} (hj : j < 14) (h : rowOK T a b n j = true) :
    0 < D6.den a b j ∧ val T.c0 n * D6.den a b j ≤ 2^26 * D6.num a b 0 j ∧
      ∀ i : D6.Degree, val (T.col i.val) n * D6.den a b j ≤ 2^26 * D6.num a b (i.val+1) j ∧
        2^26 * D6.num a b (i.val+1) j ≤ (val (T.col i.val) n + 1) * D6.den a b j := by
  simp only [rowOK, tests, frc_eq, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hd, h0⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  have t1 := test_sound rfl h1
  have t2 := test_sound rfl h2
  have t3 := test_sound rfl h3
  have t4 := test_sound rfl h4
  have t5 := test_sound rfl h5
  have t6 := test_sound rfl h6
  have hd' := (Nat.cast_lt (α := ℤ)).2 hd
  have h0' := (Nat.cast_le (α := ℤ)).2 h0
  simp only [Nat.mul_eq, Nat.add_eq] at hd' h0' t1 t2 t3 t4 t5 t6
  push_cast [sh2, sh4, sh6, sh8, sh10, sh12, E13_cast,
    m0_cast a b j hj, m1_cast a b j hj, m3_cast a b j hj, m5_cast a b j hj, m7_cast a b j hj,
    m9_cast a b j hj, m11_cast a b j hj, m13_cast a b j hj] at hd' h0' t1 t2 t3 t4 t5 t6
  refine ⟨?_, ?_, ?_⟩
  · simp only [D6.den, D6.mix]; linarith
  · simp only [D6.den, D6.num, D6.mix, D6.common, val]; linarith
  · rintro ⟨i, hi⟩
    interval_cases i <;>
      simp only [D6.den, D6.num, D6.mix, D6.plus, val, Tab.col, Nat.reduceAdd] <;>
      constructor <;> linarith

theorem table_sound {T : Tab} {lo hi : ℕ} (h : tableOK T lo hi = true) (s : ℕ) (hs : s < 32) :
    D6.Rows (knot lo hi s) (knot lo hi (s+1)) (T.p s) (T.q s) := by
  have h1 := (allBelow_iff _ 32).1 h s hs
  simp only [segOK, frc_eq] at h1
  intro j
  exact row_sound j.isLt ((allBelow_iff _ 14).1 h1 j.val j.isLt)

end Thomson18.Ordered.Fast
