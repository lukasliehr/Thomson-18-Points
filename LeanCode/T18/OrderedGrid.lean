import T18.OrderedExtreme
import T18.TreeOrdered

/-! The initial cut shrinks one closed product interval. On shifted
integers the squared chord times 10^18 is 4·10^18 − 2·10^9 t.
Floor square roots are exact natural-number operations. -/
namespace Thomson18.Ordered
noncomputable section
open scoped RealInnerProductSpace

def bound (c : Cut) (i : Pair) (u : Nat × Nat) : Nat × Nat :=
  if i = c.p then
    if high c then (threshold c, u.2) else (u.1, threshold c)
  else u

def atCut (a : Stage) (c : Cut) (i : Pair) :=
  bound c i (entry a.start i)

def radicand (t : Nat) : Nat := 4000000000000000000 - 2000000000 * t
def floorD (t : Nat) : Nat := Nat.sqrt (radicand t)

def gridPoint (u : Nat × Nat) (k : Nat) : ℝ :=
  (((32 - k : Nat) : ℝ) * floorD u.2 + (k : ℝ) * ((floorD u.1 : ℝ) + 1)) / 32000000000

def grid (a : Stage) (c : Cut) : Tree.Grid := fun i => gridPoint (atCut a c i)

def order (a : Stage) (c : Cut) : Tree.Order :=
  if high c then [(c.p, a.partner c)] else [(a.partner c, c.p)]

theorem low_sq (t : Nat) :
    (floorD t : ℝ)^2 ≤ (radicand t : ℝ) :=
  by exact_mod_cast (Nat.sqrt_le' (radicand t))

theorem high_sq (t : Nat) :
    (radicand t : ℝ) < ((floorD t : ℝ)+1)^2 :=
  by exact_mod_cast (Nat.lt_succ_sqrt' (radicand t))

theorem radicand_le (t : Nat) (x : ℝ) (hn : 0 ≤ x)
    (h : 4000000000000000000 - 2000000000 * (t : ℝ) ≤ x) :
    (radicand t : ℝ) ≤ x :=
  if e : 2000000000 * t ≤ 4000000000000000000 then
    by simpa only [radicand, Nat.cast_sub e, Nat.cast_mul, Nat.cast_ofNat] using h
  else
    by simpa only [radicand, Nat.sub_eq_zero_of_le (le_of_not_ge e), Nat.cast_zero] using hn

theorem le_radicand (t : Nat) :
    4000000000000000000 - 2000000000 * (t : ℝ) ≤ (radicand t : ℝ) :=
  have h : 4000000000000000000 ≤ radicand t + 2000000000 * t :=
    by unfold radicand; omega
  sub_le_iff_le_add.mpr (by exact_mod_cast h)

private theorem lower_grid {x : ℝ} {h : Nat} (hn : 0 ≤ x)
    (hx : 4000000000000000000 - 2000000000 * (h : ℝ) ≤ 10^18 * x^2) :
    (floorD h : ℝ) ≤ 1000000000 * x :=
  have hs := (low_sq h).trans (radicand_le h _ (by positivity) hx)
  by nlinarith only [hs, hn, Nat.cast_nonneg (α := ℝ) (floorD h)]

private theorem upper_grid {x : ℝ} {l : Nat}
    (hx : 10^18 * x^2 ≤ 4000000000000000000 - 2000000000 * (l : ℝ)) :
    1000000000 * x ≤ (floorD l : ℝ) + 1 :=
  have hs := hx.trans ((le_radicand l).trans (high_sq l).le)
  by nlinarith only [hs, Nat.cast_nonneg (α := ℝ) (floorD l)]

theorem chord_enclosure (u : Nat × Nat) (x y : ℝ) (hn : 0 ≤ x)
    (he : x^2 = 2 - 2*y)
    (h : (u.1 : ℝ) ≤ (y+1)*10^9 ∧ (y+1)*10^9 ≤ (u.2 : ℝ)) :
    gridPoint u 0 ≤ x ∧ x ≤ gridPoint u 32 :=
  let lo := lower_grid (h := u.2) hn (by linarith only [he, h.2])
  let hi := upper_grid (x := x) (l := u.1) (by linarith only [he, h.1])
  by norm_num [gridPoint]; constructor <;> linarith only [lo,hi]

theorem exceptional_product {a : Stage} {c : Cut} {Y : Configuration}
    (h : Exceptional a c Y) (i : Pair) :
    ((atCut a c i).1 : ℝ) ≤ value Y i ∧ value Y i ≤ ((atCut a c i).2 : ℝ) :=
  if e : i = c.p then
    have h' : ((atCut a c c.p).1 : ℝ) ≤ value Y c.p ∧
        value Y c.p ≤ ((atCut a c c.p).2 : ℝ) :=
      if hp : high c = true then
        have hl : (threshold c : ℝ) ≤ value Y c.p := by simpa [signed, hp] using h.2.1
        by simpa only [atCut, bound, if_true, hp] using And.intro hl (h.1 c.p).2
      else
        have hu : value Y c.p ≤ (threshold c : ℝ) := by simpa [signed, hp] using h.2.1
        by simpa only [atCut, bound, if_true, if_neg hp] using And.intro (h.1 c.p).1 hu
    e.symm ▸ h'
  else
    by simpa only [atCut, bound, if_neg e] using h.1 i

theorem exceptional_chord {a : Stage} {c : Cut} {Y : Configuration}
    (hy : Admissible Y) (h : Exceptional a c Y) :
    Tree.Contains (grid a c) (Tree.chord Y) Tree.full :=
  fun i => chord_enclosure _ _ _ (norm_nonneg _) (Tree.chord_sq hy i) (exceptional_product h i)

private theorem chord_mono {Y : Configuration} {i j : Pair} (hy : Admissible Y)
    (h : value Y j ≤ value Y i) : Tree.chord Y i ≤ Tree.chord Y j :=
  have hh : (Tree.product Y j + 1)*10^9 ≤ (Tree.product Y i + 1)*10^9 := h
  Tree.chord_order hy (by linarith only [hh])

theorem exceptional_order {a : Stage} {c : Cut} {Y : Configuration}
    (hy : Admissible Y) (h : Exceptional a c Y) : Tree.InOrder (order a c) Y :=
  if e : high c = true then
    have hq : value Y (a.partner c) ≤ value Y c.p := by simpa [signed,e] using h.2.2
    by simpa [Tree.InOrder,order,e] using chord_mono hy hq
  else
    have hq : value Y c.p ≤ value Y (a.partner c) := by simpa [signed,e] using h.2.2
    by simpa [Tree.InOrder,order,e] using chord_mono hy hq

theorem grid_invariant {a : Stage} {c : Cut} (ha : valid a = true)
    (h : a.partner c = c.p) (i : Pair) :
    grid a c (a.move.send i) = grid a c i :=
  have fixed : a.move.send c.p = c.p := h
  have hi : a.move.send i = c.p ↔ i = c.p :=
    ⟨fun eq => (twist_twice ha i).symm.trans ((congrArg a.move.send eq).trans fixed),
     fun eq => (congrArg a.move.send eq).trans fixed⟩
  have he : entry a.start (a.move.send i) = entry a.start i :=
    eq_of_beq (every_sound (box_stable ha) i)
  by simp only [grid, atCut, bound, he, hi]

theorem order_invariant {a : Stage} {c : Cut} (h : a.partner c = c.p) :
    ∀ ij ∈ order a c, (a.move.send ij.1,a.move.send ij.2) ∈ order a c :=
  have fixed : a.move.send c.p = c.p := h
  by simp [order, h, fixed]

end
end Thomson18.Ordered

