import T18.HistogramCone
import T18.GraphBoundsBernTransfer

/-! Use a single Bernstein array when a sign holds on the entire cube.
A strict counterexample transfers to the downward-rounded narrow array.
There is no determinant or multiplier at any split in this proof. -/
noncomputable section
namespace Thomson18.Histogram.Plain
open Crossing CAP.Bernstein

def grid (n V H A : ℕ) : Params :=
  ⟨n,V,H,0,A,0,1,0,1,0,1,0,1,0,1,0,1⟩

theorem expand {P : Params} {r : Bern.Compression} (hp : Pre P) (hz : P.th = 0)
    (hr : Bern.Capacity P r) {X x : ℕ} (h : Bern.dominates P r X x = true)
    (hg : Good (Bern.slim P r) x) : Good P X :=
  fun f hX hf u v hu hv =>
    ⟨le_of_not_gt fun hlt =>
      let hb : Bern.Bad P X u v true := ⟨f,hX,hf,hlt.le,fun _ => hlt⟩
      let ⟨g,hx,hg₀,_,hgt⟩ := Bern.bad_slim hp hr h hu hv hb
      (not_lt_of_ge (hg g hx hg₀ u v hu hv).1) (hgt rfl),
    fun he => False.elim ((by decide : (0:ℕ) ≠ 1) (hz.symm.trans he))⟩

theorem sign {n V H A X : ℕ} {c : Bern.Compression} {small : ℕ}
    (hX : rootOk (grid n V H A) X = true)
    (hc : Bern.Capacity (grid n V H A) c)
    (hm : Bern.dominates (grid n V H A) c (rootX (grid n V H A) X) small = true)
    (hg : Good (Bern.slim (grid n V H A) c) small)
    (x y z : ℝ) (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) (hz : 0 ≤ z ∧ z ≤ 1) :
    0 ≤ pEval (grid n V H A) X x y z :=
  let hpre := (rootOk_eq _ _ hX).1
  let he := expand hpre rfl hc hm hg
  (root_sound _ _ hX he x y z
    (by simpa only [grid,Nat.cast_zero,Nat.cast_one,sub_zero,div_one] using hx.1)
    (by simpa [grid] using hx.2)
    (by simpa [grid] using hy.1) (by simpa [grid] using hy.2)
    (by simpa [grid] using hz.1) (by simpa [grid] using hz.2)).1

theorem certified {r : Index} {a b c : Bool} {P : Params} {A s : ℕ}
    (hs : 0 < s) (h : (Code.program r a b c).agreesR P A s = true)
    (hp : ∀ x y z : ℝ, (0 ≤ x ∧ x ≤ 1) → (0 ≤ y ∧ y ≤ 1) → (0 ≤ z ∧ z ≤ 1) →
      0 ≤ pEval P A x y z) : TripleCheck r a b c :=
  fun x hx y hy z hz _ =>
    let hw : ∀ a, 0 < Bern.width (Code.span a) :=
      fun a => DrawingCounts.Triple.Trial.Code.span_pos .gm a
    let ⟨hx',ex⟩ := Bern.Span.param (hw a) (Code.span_in hx)
    let ⟨hy',ey⟩ := Bern.Span.param (hw b) (Code.span_in hy)
    let ⟨hz',ez⟩ := Bern.Span.param (hw c) (Code.span_in hz)
    have h₀ := div_nonneg (hp _ _ _ hx' hy' hz') (Nat.cast_nonneg (α := ℝ) s)
    have h₁ := h₀.trans_eq (R.agreesR_sound hs h _ _ _).symm
    sub_nonneg.mp (by simpa only [Code.program_val,ex,ey,ez] using h₁)

#print axioms certified
end Thomson18.Histogram.Plain
