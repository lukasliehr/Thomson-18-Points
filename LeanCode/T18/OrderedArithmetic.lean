import T18.OrderedNode
import T18.OrderedNumerical

/-! C11. A sufficient condition using only integer arithmetic.
Trimming is permitted via the exact order comparisons retained at the
leaf. It suffices to check the final tightened box at each leaf. -/
namespace Thomson18.Ordered.Replay
noncomputable section
open D6

def integerGrid (a : Stage) (c : Cut) : D6.Grid := fun i k =>
  let u := atCut a c i
  (((32-k : Nat) : ℤ) * floorD u.2 + (k : ℤ) * ((floorD u.1 : ℤ)+1))

theorem integerGrid_eq (a : Stage) (c : Cut) :
    realGrid (integerGrid a c) = grid a c :=
  funext fun i => funext fun k => by
    simp only [realGrid, integerGrid, grid, gridPoint, Int.cast_add, Int.cast_mul,
      Int.cast_natCast, Int.cast_one]

def CanTrim (g : D6.Grid) (o : Tree.Order) (b d : Box) : Prop :=
  ∀ i : Pair,
    (g i (d i.val).1 ≤ g i (b i.val).1 ∨
       ∃ j : Pair, (j,i) ∈ o ∧ g i (d i.val).1 ≤ g j (b j.val).1) ∧
    (g i (b i.val).2 ≤ g i (d i.val).2 ∨
       ∃ j : Pair, (i,j) ∈ o ∧ g j (b j.val).2 ≤ g i (d i.val).2)

theorem le_scale {x y : ℤ} (h : x ≤ y) :
    (x:ℝ)/32000000000 ≤ (y:ℝ)/32000000000 :=
  div_le_div_of_nonneg_right (Int.cast_le.mpr h) (by norm_num)

theorem realTrims {g : D6.Grid} {o : Tree.Order} {b d : Box}
    (h : CanTrim g o b d) : Tree.Trims (D6.realGrid g) o b d :=
  fun i => ⟨(h i).1.imp le_scale (fun ⟨j,hj,v⟩ => ⟨j,hj,le_scale v⟩),
    (h i).2.imp le_scale (fun ⟨j,hj,v⟩ => ⟨j,hj,le_scale v⟩)⟩

def NumericLeaf (g : D6.Grid) (o : Tree.Order) : Price :=
  fun _ b => ∃ d : Box, CanTrim g o b d ∧ Numeric g d

theorem numeric_leaf {g : D6.Grid} {o : Tree.Order} {i : Nat} {b : Box}
    (h : NumericLeaf g o i b) : Leaf (realGrid g) o i b :=
  let ⟨_,ht,hv⟩ := h
  fun Y hy ho hb => lt_of_not_ge fun he =>
    let hh := Tree.trim (realTrims ht) (Y := Y) ⟨⟨hy,he⟩,ho,hb⟩
    he.not_gt (numerical_sound hv hy hh.2.2)

variable {m : Move} {P Q : Price}

theorem mono_leaves (h : ∀ i b, P i b → Q i b) :
    ∀ (d : Nat) {n t : Nat} {b : Box} {base : Nat},
      Leaves m P d n t b base → Leaves m Q d n t b base
  | 0, _, _, _, _, e => False.elim e
  | d+1, n, t, b, base, e =>
    if hn : Nat.beq n 1 = true then
      have hp : P base b := by simpa only [Leaves, if_pos hn] using e
      by simpa only [Leaves, if_pos hn] using h _ _ hp
    else
      have he : Leaves m P d (size t) (left t) (child m t false b) base ∧
          Leaves m P d (Nat.sub n (size t)) (right t) (child m t true b) (base + size t) :=
        by simpa only [Leaves, if_neg hn] using e
      by simpa only [Leaves, if_neg hn] using And.intro (mono_leaves h d he.1) (mono_leaves h d he.2)

theorem mono_prices (h : ∀ i b, P i b → Q i b) :
    ∀ t : Node, ∀ {b : Box} {base : Nat}, Prices m P t b base → Prices m Q t b base
  | .atom n t, b, base, e => mono_leaves (m := m) h 96 (n := n) (t := t) (base := base) (b := b) e
  | .fork i k l r, b, base, e =>
    have hp : Prices m P l (Tree.below b i k) base ∧
        Prices m P r (Tree.above b i k) (base+l.leaves) := e
    And.intro (mono_prices h l hp.1) (mono_prices h r hp.2)

def Numbers (j : Job) : Prop :=
  Prices j.a.move (NumericLeaf (integerGrid j.a j.c) (order j.a j.c)) j.tree Tree.full 0

theorem numbers_priced {j : Job} (h : Numbers j) : Priced j :=
  have hp : Prices j.a.move (Leaf (realGrid (integerGrid j.a j.c)) (order j.a j.c))
      j.tree Tree.full 0 :=
    mono_prices (P := NumericLeaf (integerGrid j.a j.c) (order j.a j.c))
      (fun _ _ hh => numeric_leaf hh) j.tree h
  by simpa only [integerGrid_eq, Priced] using hp

end
end Thomson18.Ordered.Replay

