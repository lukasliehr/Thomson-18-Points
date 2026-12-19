import T18.OrderedKernel
import T18.GraphBoundsDefs
import T18.Penalty

/-! The product-box interpretation of the finite pair numbering. -/
namespace Thomson18.Ordered
open scoped RealInnerProductSpace
noncomputable section

theorem ends_spec (p : Pair) :
    (ends p).1 < (ends p).2 ∧ Queue.pairNo (ends p).1 (ends p).2 = p.val :=
  let h := Bool.and_eq_true_iff.mp (every_sound (Bool.and_eq_true_iff.mp lex_checked).1 p)
  ⟨Nat.blt_eq.mp h.1, Nat.beq_eq.mp h.2⟩

theorem pos_spec (i j : Label) (h : i < j) : ends (pos i j) = (i,j) :=
  have hh := Queue.allPairs_sound (Bool.and_eq_true_iff.mp lex_checked).2 i j
  have ht := Nat.blt_eq.mpr (show i.val < j.val from h)
  by simpa only [ht,if_true,beq_iff_eq] using hh

theorem entry_ends (b : Nat) (p : Pair) :
    Queue.ends b (ends p).1 (ends p).2 = entry b p :=
  by simp only [Queue.ends, entry, (ends_spec p).2]

def value (Y : Configuration) (p : Pair) : ℝ :=
  (⟪Y (ends p).1, Y (ends p).2⟫ + 1) * 10^9

def InBox (b : Nat) (Y : Configuration) : Prop :=
  ∀ p : Pair, ((entry b p).1 : ℝ) ≤ value Y p ∧ value Y p ≤ ((entry b p).2 : ℝ)

theorem inBox_iff (b : Nat) (Y : Configuration) : InBox b Y ↔ Queue.Fits b Y :=
  ⟨fun h i j hij =>
    have hp := pos_spec i j hij
    have he : entry b (pos i j) = Queue.ends b i j :=
      by simpa only [hp] using (entry_ends b (pos i j)).symm
    by simpa only [value, he, hp] using h (pos i j),
    fun h p =>
    by simpa only [entry_ends, value] using h _ _ (ends_spec p).1⟩

def perm (m : Move) (h : m.valid = true) : Equiv.Perm Label :=
  m.labels.perm (Bool.and_eq_true_iff.mp h).1

theorem image_cases {m : Move} (h : m.valid = true) (p : Pair) :
    ends (m.send p) = (perm m h (ends p).1, perm m h (ends p).2) ∨
    ends (m.send p) = (perm m h (ends p).2, perm m h (ends p).1) :=
  let hx := Bool.or_eq_true_iff.mp (every_sound (Bool.and_eq_true_iff.mp h).2 p)
  hx.imp eq_of_beq eq_of_beq

theorem value_perm {m : Move} (h : m.valid = true) (Y : Configuration) (p : Pair) :
    value (Y ∘ perm m h) p = value Y (m.send p) :=
  (image_cases h p).elim
    (fun e => by simp only [value, Function.comp_apply, e])
    (fun e => by simp only [value, Function.comp_apply, e, real_inner_comm])

theorem inBox_perm {m : Move} (h : m.valid = true) {b : Nat} (hs : stable b m = true)
    {Y : Configuration} (hy : InBox b Y) : InBox b (Y ∘ perm m h) :=
  fun p =>
    have he : entry b (m.send p) = entry b p := eq_of_beq (every_sound hs p)
    by simpa only [value_perm h, he] using hy (m.send p)

end
end Thomson18.Ordered
