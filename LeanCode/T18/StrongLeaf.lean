import T18.StrongNumeric

/-! Once the structural proof is available, the only comparison left on
each visit is the degree-six integer bound. -/
namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
open Ordered.D6 (Numeric)

def Arithmetic (g : IntegerGrid) : Plan → Box → Nat → Prop
  | .batch n t, b, start => Leaves (fun _ c => Numeric g c) 101 n t b start
  | .fork i k l r, b, start =>
      Arithmetic g l (below b i k) start ∧ Arithmetic g r (above b i k) (start + size l)

theorem batch_complete {g : IntegerGrid} {b : Box} {d n t start : Nat}
    (hs : shape d n t b = true)
    (ha : Leaves (fun _ c => Numeric g c) d n t b start) : Scan g d n t b := by
  induction d generalizing n t b start
  · exact False.elim ha
  case succ d ih =>
    by_cases e : Nat.beq n 1 = true
    · simp only [Scan, shape, Leaves, if_pos e] at hs ha ⊢
      exact ⟨Nat.beq_eq.mp hs, ha⟩
    · simp only [Scan, shape, Leaves, if_neg e, Bool.and_eq_true] at hs ha ⊢
      exact ⟨hs.1, ih hs.2.1 ha.1, ih hs.2.2 ha.2⟩

theorem compare_of_arithmetic {g : IntegerGrid} {t : Plan} {b : Box} {start : Nat}
    (hv : Verified t b) (ha : Arithmetic g t b start) : Compare g t b := by
  induction hv generalizing start
  case batch n t b hs =>
    exact batch_complete (g := g) (start := start) hs ha
  case fork i k l r b hi _ _ ihl ihr =>
    exact ⟨hi, ihl (start := start) (show _ ∧ _ from ha).1,
      ihr (start := start + size l) (show _ ∧ _ from ha).2⟩

/-- An accepted batch has a certificate at every numbered leaf.
The left and right subtrees use consecutive, disjoint ranges. -/
theorem cover_batch {P : Nat → Box → Prop} {d n t start : Nat} {b : Box}
    (hs : shape d n t b = true) (ha : Leaves P d n t b start)
    {j : Nat} (lo : start ≤ j) (hi : j < start + n) : ∃ box, P j box := by
  induction d generalizing n t b start
  · exact False.elim ha
  case succ d ih =>
    by_cases e : Nat.beq n 1 = true
    · exact let en := Nat.beq_eq.mp e
            let eq : start = j := by omega
            ⟨b, eq ▸ (show P start b by simpa only [Leaves, if_pos e] using ha)⟩
    · simp only [shape, Leaves, if_neg e, Bool.and_eq_true] at hs ha
      exact if hj : j < start + leftSize t then
        ih hs.2.1 ha.1 lo hj
      else
        ih hs.2.2 ha.2 (Nat.le_of_not_lt hj)
          (show j < start + leftSize t + (n - leftSize t) by omega)

theorem cover_arithmetic {g : IntegerGrid} {t : Plan} {b : Box} {start j : Nat}
    (hv : Verified t b) (ha : Arithmetic g t b start) (lo : start ≤ j)
    (hi : j < start + size t) : ∃ c, Numeric g c := by
  induction hv generalizing start
  case batch n t b hs =>
    exact cover_batch (P := fun _ c => Numeric g c) hs ha lo hi
  case fork i k l r b _ _ _ ihl ihr =>
    exact if hj : j < start + size l then
      ihl ((show _ ∧ _ from ha).1) lo hj
    else
      ihr ((show _ ∧ _ from ha).2) (Nat.le_of_not_lt hj)
        (by simpa only [size, Nat.add_assoc] using hi)

end
end Thomson18.Strong

