import T18.StrongProof
import T18.OrderedNumerical

/-! Convert the C10 reduction to integer arithmetic. Checking a branch
requires both children. A leaf consumes exactly one leaf record. An empty
batch, a noninterior split or trailing data prevents acceptance. -/
namespace Thomson18.Strong
open Thomson18.Tree
noncomputable section
open Ordered.D6 (Numeric realGrid)

abbrev IntegerGrid := Ordered.D6.Grid

def integerGrid {r : Queue.Row} (hr : r ∈ Queue.records) : IntegerGrid := fun p k =>
  let σ := (Queue.perm hr).symm
  let u := rowInterval r (σ (Ordered.ends p).1) (σ (Ordered.ends p).2)
  (((32 - k : Nat) : ℤ) * Ordered.floorD u.2 +
    (k : ℤ) * ((Ordered.floorD u.1 : ℤ) + 1))

theorem grid_eq {r : Queue.Row} (hr : r ∈ Queue.records) :
    realGrid (integerGrid hr) = recordGrid hr := by
  funext p k
  simp [realGrid,integerGrid,recordGrid,Ordered.gridPoint]

/-- Arithmetic for the packed words of a short subtree. This includes
the strict structural checks so a malformed input is never a vacuous case. -/
def Scan (g : IntegerGrid) : Nat → Nat → Nat → Box → Prop
  | 0, _, _, _ => False
  | d+1, n, t, box =>
    if Nat.beq n 1 then t = 0 ∧ Numeric g box else
      legal n t box = true ∧
      Scan g d (leftSize t) (leftCode t) (below box (axis t) (cut t)) ∧
      Scan g d (Nat.sub n (leftSize t)) (rightCode t) (above box (axis t) (cut t))

theorem scan_sound {g : IntegerGrid} {d n t : Nat} {b : Box} (hs : Scan g d n t b)
    (start : Nat) : shape d n t b = true ∧
      Leaves (priced (realGrid g)) d n t b start := by
  induction d generalizing n t b start
  · exact False.elim hs
  case succ d ih =>
    by_cases h : Nat.beq n 1 = true
    · simp only [Scan, shape, Leaves, if_pos h] at hs ⊢
      exact ⟨Nat.beq_eq.mpr hs.1, fun _ => Ordered.D6.numerical_sound hs.2⟩
    · simp only [Scan, shape, Leaves, if_neg h, Bool.and_eq_true] at hs ⊢
      exact let l := ih hs.2.1 start
            let r := ih hs.2.2 (start + leftSize t)
            ⟨⟨hs.1,l.1,r.1⟩,l.2,r.2⟩

def Compare (g : IntegerGrid) : Plan → Box → Prop
  | .batch n t, b => Scan g 101 n t b
  | .fork i k l r, b =>
      interior i k b = true ∧ Compare g l (below b i k) ∧ Compare g r (above b i k)

theorem compare_sound {g : IntegerGrid} {t : Plan} {b : Box} (h : Compare g t b)
    (start : Nat) : Verified t b ∧ Prices (realGrid g) t b start := by
  induction t generalizing b start
  case batch n t =>
    exact let v := scan_sound (show Scan g 101 n t b from h) start
          ⟨Verified.batch v.1, v.2⟩
  case fork i k l r ihl ihr =>
    exact let hh : interior i k b = true ∧ Compare g l (below b i k) ∧
                  Compare g r (above b i k) := h
          let v := ihl hh.2.1 start
          let w := ihr hh.2.2 (start + size l)
          ⟨Verified.fork hh.1 v.1 w.1, v.2, w.2⟩

end
end Thomson18.Strong

