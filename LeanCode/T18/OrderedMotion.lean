import T18.OrderedGrid
import T18.OrderedShape

/-! Soundness of the two-child orbit split. The common child may
restrict a second index only after verifying full invariance of the
current runs. A violating index is sent to the marked one. -/
namespace Thomson18.Ordered.Replay
noncomputable section
open scoped Classical

variable {a : Stage} {c : Cut} {m : Move} {b : Box} {t : Nat}
variable {g : Tree.Grid} {o : Tree.Order} {Y : Configuration}

def restrict (b : Box) (i k : Nat) (h : Bool) : Box :=
  if h then Tree.above b i k else Tree.below b i k

theorem restrict_poss {i : Pair} {k : Nat} {h : Bool}
    (hy : Tree.Possible g o b Y)
    (hs : Tree.Side h (g i k) (Tree.chord Y i)) :
    Tree.Possible g o (restrict b i.val k h) Y :=
  ⟨hy.1, hy.2.1,
    by cases h
       · exact Tree.below_contains hy.2.2 i k hs
       · exact Tree.above_contains hy.2.2 i k hs⟩

theorem descend (ha : axis t < 153) (hy : Tree.Possible g o b Y) (h : Bool)
    (hu : Tree.Side h (g (pair (axis t)) (index t)) (Tree.chord Y (pair (axis t))))
    (hv : atBoth t h = true →
      Tree.Side h (g (m.send (pair (axis t))) (index t)) (Tree.chord Y (m.send (pair (axis t))))) :
    Tree.Possible g o (child m t h b) Y :=
  have hi : (pair (axis t)).val = axis t := Nat.mod_eq_of_lt ha
  have hz : Tree.Possible g o (restrict b (axis t) (index t) h) Y :=
    by simpa only [hi] using restrict_poss hy hu
  if e : atBoth t h = true then
    by simpa only [child, if_pos e, restrict] using restrict_poss hz (hv e)
  else
    by simpa only [child, if_neg e, restrict] using hz

theorem stable_here (ha : valid a = true)
    (h : allowed a.move (a.partner c == c.p) t b = true) (hm : motion t = true) :
    Tree.Stable (grid a c) (order a c) b a.move :=
  have hs : a.partner c = c.p ∧ movable a.move b = true :=
    by simpa [allowed,hm] using h
  ⟨move_ok ha, grid_invariant ha hs.1,
    fun i => eq_of_beq (every_sound hs.2 i), order_invariant hs.1⟩

private theorem opposite {t : Nat} : atBoth t (!side t) = false := by
  cases e : side t <;> simp [atBoth,e]

theorem progress (ha : valid a = true) (hi : axis t < 153)
    (h : allowed a.move (a.partner c == c.p) t b = true)
    (hy : Tree.Possible (grid a c) (order a c) b Y) :
    ∃ s : Bool, ∃ Z, Tree.Possible (grid a c) (order a c) (child a.move t s b) Z :=
  let i := pair (axis t)
  let j := a.move.send i
  let k := index t
  let g := grid a c
  have one : ∀ Z, Tree.Possible g (order a c) b Z →
      ¬Tree.Side (side t) (g i k) (Tree.chord Z i) →
      Tree.Possible g (order a c) (child a.move t (!side t) b) Z :=
    fun _ hz hn => descend hi hz _ (Tree.other hn)
      (fun e => False.elim (Bool.false_ne_true (opposite.symm.trans e)))
  if h₁ : Tree.Side (side t) (g i k) (Tree.chord Y i) then
    if h₂ : atBoth t (side t) = true → Tree.Side (side t) (g j k) (Tree.chord Y j) then
      ⟨side t, Y, descend hi hy (side t) h₁ h₂⟩
    else
      let ⟨hm,hj⟩ := Classical.not_imp.mp h₂
      let hs := stable_here ha h (Bool.and_eq_true_iff.mp hm).1
      let σ := Tree.labelMove a.move hs.valid
      have hn : ¬Tree.Side (side t) (g i k) (Tree.chord (Y ∘ σ) i) :=
        fun e => hj (by simpa only [σ, Tree.chord_perm, g, hs.grid i, j] using e)
      ⟨!side t, Y ∘ σ, one _ (Tree.move hs hy) hn⟩
  else
    ⟨!side t, Y, one Y hy h₁⟩

end
end Thomson18.Ordered.Replay

