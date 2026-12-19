import T18.TreeNumeric
import T18.GlobalBoxes

/-!
Section 6.2. Each whole-graph box uses the ordinary source-graph bounds.
Its 16 equal subintervals have the same endpoints as the even knots of
the 32-piece grid proved for the tree, including the 0.36 widening.
-/
noncomputable section
namespace Thomson18.Whole.Factor
open Queue

/-- The source graph and the ordinary bounds determine the grid. -/
private def source (g : ℕ) : Tree.Ticket := ⟨g,g,.cuts,⟨0,0⟩,0,0,1,0⟩

def endpoints (g : ℕ) (i j : Label) : ℕ × ℕ :=
  let c := (Tree.commonSet g i j).card
  if edge g i j then (Tree.edgeD .cuts c,715541752)
  else (Tree.commonD c, Tree.nonedgeD .cuts c (Tree.sparseSet g i j).card)

def scale (d : ℕ) : ℤ := if d = 5 then 1 else 2
def unit (d : ℕ) : ℤ := scale d * 16000000000

/-- Increasing chord grid. The upper terminating integer gets one extra unit. -/
def knot (d g : ℕ) (i j : Label) (s : ℕ) : ℤ :=
  let u := endpoints g i j
  scale d * ((16 - (s:ℤ))*u.2 + (s:ℤ)*((u.1:ℤ)+1))

theorem start_pos (g : ℕ) (i j : Label) : 0 < (endpoints g i j).2 := by
  simp only [endpoints, Tree.nonedgeD]
  split_ifs <;> norm_num

theorem knot_pos (d g : ℕ) (i j : Label) {s : ℕ} (hs : s ≤ 16) : 0 < knot d g i j s :=
  let u := endpoints g i j
  have h0 : (0:ℤ) < u.2 := by exact_mod_cast start_pos g i j
  have hu : (0:ℤ) < (u.1:ℤ) + 1 := by positivity
  have hsc : 0 < scale d := by unfold scale; split <;> decide
  mul_pos hsc
    ((Nat.eq_zero_or_pos s).elim
      (fun hz => by
        simpa only [hz, Nat.cast_zero, zero_mul, sub_zero, add_zero] using mul_pos (show (0:ℤ) < 16 by decide) h0)
      (fun hp => add_pos_of_nonneg_of_pos
        (mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hs : (s:ℤ) ≤ 16)) h0.le)
        (mul_pos (show (0:ℤ) < s by exact_mod_cast hp) hu)))

theorem even_grid (d g : ℕ) (i j : Label) (hij : i < j) (s : ℕ) :
    2 * knot d g i j s =
      scale d * Tree.intGrid (source g) (Ordered.pos i j) (2*s) := by
  simp only [knot, Tree.intGrid, Ordered.pos_spec i j hij, Nat.cast_mul, Nat.cast_ofNat,
    endpoints, Tree.floors, source]
  ring

theorem contains {X : Configuration} {g : ℕ} (hx : Admissible X)
    (hd : Geometric X) (hg : Realizes X g) (d : ℕ) (i j : Label) (hij : i < j) :
    (knot d g i j 0:ℝ) ≤ unit d * ‖X i-X j‖ ∧
      unit d * ‖X i-X j‖ ≤ (knot d g i j 16:ℝ) :=
  let f := Tree.intGrid (source g) (Ordered.pos i j)
  have he : (f 0:ℝ) / 32000000000 ≤ ‖X i-X j‖ ∧ ‖X i-X j‖ ≤ (f 32:ℝ) / 32000000000 := by
    simpa only [← Tree.intGrid_eq, Tree.full, Tree.chord, Ordered.pos_spec i j hij,
      Ordered.D6.realGrid] using Tree.grid_cover (s := source g) hx hd hg (Ordered.pos i j)
  have hl : (2:ℝ) * knot d g i j 0 = (scale d:ℝ) * (f 0:ℝ) := by
    exact_mod_cast even_grid d g i j hij 0
  have hu : (2:ℝ) * knot d g i j 16 = (scale d:ℝ) * (f 32:ℝ) := by
    exact_mod_cast even_grid d g i j hij 16
  have hsc : (0:ℝ) ≤ scale d := by unfold scale; split <;> norm_num
  have hl' := mul_le_mul_of_nonneg_left he.1 hsc
  have hu' := mul_le_mul_of_nonneg_left he.2 hsc
  by simp only [unit,Int.cast_mul,Int.cast_ofNat]
     exact ⟨by linarith only [hl,hl'], by linarith only [hu,hu']⟩

theorem active_segment {X : Configuration} {g : ℕ} (hx : Admissible X)
    (hd : Geometric X) (hg : Realizes X g) (d : ℕ) (i j : Label) (hij : i < j) :
    ∃ s : Fin 16, ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ x+y = 1 ∧
      knot d g i j s.val*x + knot d g i j (s.val+1)*y = unit d * ‖X i-X j‖ :=
  let ⟨hl,hu⟩ := contains hx hd hg d i j hij
  let ⟨s,_,hs,h1,h2⟩ := Ordered.D6.locate (knot d g i j) _ 0 hl (show 0 < 16 by decide) hu
  ⟨⟨s,hs⟩, Ordered.D6.barycentric h1 h2⟩

end Thomson18.Whole.Factor

