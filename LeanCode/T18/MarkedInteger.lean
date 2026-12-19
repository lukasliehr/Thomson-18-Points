import T18.MarkedSquare
import T18.MarkedAlgebra

/-! Integer test for a single marked tensor box (separation/marked.cpp).
The four arrays are lower enclosures of P and Q, lower and upper
enclosures of the determinant. The orientation sign is included in Q. -/
namespace Thomson18.Marked
open scoped RealInnerProductSpace
open Finset
noncomputable section

namespace Leaf

def grid : ℤ := 2^30

def row (p q l u a b c : ℤ) : Prop :=
  let v := p*grid + (q-c) * (if c ≤ q then a else b)
  let w := if 0 ≤ c then l*grid + a*b else u*grid + ((a+b)^2+3)/4
  0 ≤ v*(a+b) + c*w

private theorem round_up (a b : ℤ) :
    ((a:ℝ)+b)^2/4 ≤ ((((a+b)^2+3)/4 : ℤ) : ℝ) :=
  let h : (a+b)^2 ≤ ((a+b)^2+3)/4*4 := by omega
  (div_le_iff₀ (by norm_num : (0:ℝ) < 4)).mpr (by exact_mod_cast h)

theorem real_row {p q l u a b c : ℤ} (hr : row p q l u a b c) :
    0 ≤ ((p:ℝ)*grid + ((q:ℝ)-c)*extremum q c a b)*((a:ℝ)+b) +
      (c:ℝ)*support c a b ((l:ℝ)*grid) ((u:ℝ)*grid) :=
  let x : ℤ := if c ≤ q then a else b
  let y : ℤ := if 0 ≤ c then l*grid + a*b else u*grid + ((a+b)^2+3)/4
  let hs : 0 ≤ ((p:ℝ)*grid + ((q:ℝ)-c)*x)*((a:ℝ)+b) + (c:ℝ)*y := by
    exact_mod_cast (show 0 ≤ (p*grid + (q-c)*x)*(a+b) + c*y from hr)
  let hx : (x:ℝ) = extremum q c a b := by simp [x,extremum]
  let hy : (c:ℝ)*y ≤ (c:ℝ)*support c a b ((l:ℝ)*grid) ((u:ℝ)*grid) :=
    if h : 0 ≤ c then by simp [y,support,h]
    else
      let h₀ : (c:ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge h)
      let h₁ : support c a b ((l:ℝ)*grid) ((u:ℝ)*grid) ≤ (y:ℝ) := by
        simpa [support,y,h,add_comm] using add_le_add_right (round_up a b) ((u:ℝ)*grid)
      mul_le_mul_of_nonpos_left h₁ h₀
  hs.trans (add_le_add (by rw [hx]) hy)

theorem grid_pos : (0:ℝ) < grid := by norm_num [grid]

/-- The scale of the two polynomial arrays may be chosen separately
for each root box. The determinant and its square root use the fixed grid. -/
theorem integer_leaf {ι : Type} [Fintype ι] (w : ι → ℝ) (hw : ∑ i, w i = 1)
    (h0 : ∀ i, 0 ≤ w i) (p q l u : ι → ℤ) (a b c : ℤ)
    (ha : 0 ≤ a) (hb : 0 < b) {D P Q s : ℝ} (hs : 0 < s)
    (haz : (a:ℝ) ≤ (grid:ℝ)*Real.sqrt D) (hzb : (grid:ℝ)*Real.sqrt D ≤ b)
    (hl : avg w (fun i => (l i:ℝ)*grid) ≤ ((grid:ℝ)*Real.sqrt D)^2)
    (hu : ((grid:ℝ)*Real.sqrt D)^2 ≤ avg w (fun i => (u i:ℝ)*grid))
    (hp : avg w (fun i => (p i:ℝ)*grid) ≤ (P*s)*grid)
    (hq : avg w (fun i => (q i:ℝ)) ≤ Q*s)
    (test : ∀ i, row (p i) (q i) (l i) (u i) a b c) :
    0 ≤ P + Q*Real.sqrt D :=
  let he := positive w _ _ _ _ hw h0 (by exact_mod_cast ha) (by exact_mod_cast hb)
    haz hzb hl hu hp hq (c:ℝ) (fun i => real_row (test i))
  let e : (P*s)*(grid:ℝ) + Q*s*((grid:ℝ)*Real.sqrt D) =
      (P + Q*Real.sqrt D)*(s*(grid:ℝ)) := by ring
  nonneg_of_mul_nonneg_left (he.trans_eq e) (mul_pos hs grid_pos)

end Leaf
end
end Thomson18.Marked

