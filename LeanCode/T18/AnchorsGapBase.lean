import T18.AnchorsReflHorner
import T18.AnchorsPairParts
import T18.AnchorsValue

/-! # One common-free band from a two-array Bernstein certificate

The band uses the coordinates `(r, s, x)` with `t = lo + (hi - lo) x`, so that all three
variables are nonnegative on the box.  Two sparse integer tables are rounded-down copies of
`2^B` times the slack (the interpolated record polynomial minus a margin) and of the guard
(minus the product of the two Cauchy margins).  The two-array checker shows that the first
table is nonnegative wherever the second one is nonpositive. -/
namespace Thomson18.Anchors
open CAP CAP.Bernstein Refl

/-- The test of one band at the triples that pass both Cauchy inequalities. -/
def GapQ (R S : Record) (r0 s0 lo hi z : ℚ) : Prop :=
  ∀ r s t : ℝ, (r0:ℝ) ≤ r → r ≤ 2 → (s0:ℝ) ≤ s → s ≤ 2 → (lo:ℝ) ≤ t → t ≤ hi →
    guard r s t ≤ 0 → 0 < blend R S lo hi z r s t

theorem gap_row {D E : Data} {R S : Record} (hD : Fits D R) (hE : Fits E S)
    (CD CE : List Pol) (fD : flatAll CD = true) (fE : flatAll CE = true)
    (kD : ∀ r s t : ℝ, ev (coreP D vT) r s t = ev (horner vT CD) r s t)
    (kE : ∀ r s t : ℝ, ev (coreP E vT) r s t = ev (horner vT CE) r s t)
    (p : Params) (xs ys : List Mon) (vx : valid p xs = true) (vy : valid p ys = true)
    (rx : rootOk p (pack p xs) = true) (ry : rootOk p (pack p ys) = true)
    (safe : Pair.Safe p (rootX p (pack p xs)) (rootX p (pack p ys)))
    (r0 s0 lo hi z eps sc : ℚ) (hw : lo < hi) (heps : 0 < eps) (hsc : 0 < sc)
    (hr0 : 0 ≤ r0) (hs0 : 0 ≤ s0)
    (b1 : ((p.c1:ℝ) - p.o1)/p.q1 = r0) (b1' : ((p.c1:ℝ) + p.w1 - p.o1)/p.q1 = 2)
    (b2 : ((p.c2:ℝ) - p.o2)/p.q2 = s0) (b2' : ((p.c2:ℝ) + p.w2 - p.o2)/p.q2 = 2)
    (b3 : ((p.c3:ℝ) - p.o3)/p.q3 = 0) (b3' : ((p.c3:ℝ) + p.w3 - p.o3)/p.q3 = 1)
    (cx : nonneg (sub (rowP D.c E.c CD CE lo hi z eps (add (smul (hi - lo) vT) (con lo)))
      (smul sc (ofMons xs))) = true)
    (cy : nonneg (sub (guardP (add (smul (hi - lo) vT) (con lo)))
      (smul sc (ofMons ys))) = true) :
    GapQ R S r0 s0 lo hi z := by
  intro r s t hr hr2 hs hs2 hl hu hg
  have hw' : (0:ℝ) < (hi:ℝ) - lo := by
    have : (lo:ℝ) < hi := by exact_mod_cast hw
    linarith
  have x0 : 0 ≤ (t - lo)/((hi:ℝ) - lo) := div_nonneg (sub_nonneg.mpr hl) hw'.le
  have x1 : (t - lo)/((hi:ℝ) - lo) ≤ 1 := (div_le_one hw').mpr (by linarith)
  have r0' : (0:ℝ) ≤ r := le_trans (by exact_mod_cast hr0) hr
  have s0' : (0:ℝ) ≤ s := le_trans (by exact_mod_cast hs0) hs
  have hm : ((hi:ℝ) - lo) * ((t - lo)/((hi:ℝ) - lo)) = t - lo := mul_div_cancel₀ _ hw'.ne'
  have eτ : ev (add (smul (hi - lo) vT) (con lo)) r s ((t - lo)/((hi:ℝ) - lo)) = t := by
    rw [ev_add, ev_smul, ev_vT, ev_con]
    push_cast
    linarith
  have hX := ev_nonneg r s _ cx r0' s0' x0
  have hY := ev_nonneg r s _ cy r0' s0' x0
  rw [ev_sub, ev_smul, ev_ofMons, rowP_sound r s _ hD hE CD CE fD fE kD kE, eτ] at hX
  rw [ev_sub, ev_smul, ev_ofMons, guardP_sound, eτ] at hY
  have sc' : (0:ℝ) < sc := by exact_mod_cast hsc
  have e' : (0:ℝ) < eps := by exact_mod_cast heps
  have yneg : value ys r s ((t - lo)/((hi:ℝ) - lo)) ≤ 0 := by
    by_contra h
    have := mul_pos sc' (not_le.mp h)
    linarith
  have xnn := Pair.parts_sound p (pack p xs) (pack p ys) rx ry safe r s
    ((t - lo)/((hi:ℝ) - lo))
    (by rw [b1]; exact hr) (by rw [b1']; exact hr2) (by rw [b2]; exact hs)
    (by rw [b2']; exact hs2) (by rw [b3]; exact x0) (by rw [b3']; exact x1)
    (by rw [sparse_eq vy]; exact yneg)
  rw [sparse_eq vx] at xnn
  have := mul_nonneg sc'.le xnn
  linarith

end Thomson18.Anchors
