import T18.HistogramMixedSorted

/-! One noncontact pair or two noncontact pairs. Two of the variables
share the same product interval. Sort only these two variables, then
check three of their four initial squares in the normalized coordinates. -/
noncomputable section
namespace Thomson18.Histogram.Mixed
open CAP.Bernstein Crossing Crossing.Bern
open Shared (determinant)

def sector (X i j a b : ℕ) := child thin j b (child thin i a X)

structure Three (i j X Y : ℕ) : Prop where
  h00 : Safe thin (sector X i j 0 0) (sector Y i j 0 0)
  h10 : Safe thin (sector X i j 1 0) (sector Y i j 1 0)
  h11 : Safe thin (sector X i j 1 1) (sector Y i j 1 1)

theorem Three.branch {X Y i j : ℕ} (h : Three i j X Y) {x y : ℝ} (hxy : x ≤ y) :
    Safe thin (sector X i j (side (1-x) x) (side (1-y) y))
      (sector Y i j (side (1-x) x) (side (1-y) y)) :=
  if hx : 1-x ≤ x then
    have hy : 1-y ≤ y := by linarith
    by simpa only [side,hx,hy,if_true] using h.h00
  else if hy : 1-y ≤ y then
    by simpa only [side,if_neg hx,hy,if_true] using h.h10
  else by simpa only [side,if_neg hx,if_neg hy] using h.h11

theorem Three.impossible {X Y i j : ℕ} (h : Three i j X Y) (hij : i < j) (hj : j ≤ 2)
    {v : ℕ → ℝ} (hxy : v i ≤ v j) (bad : Failure X Y (fun k => 1-v k) v) :
    False :=
  let ⟨_,_,h₁,e₁⟩ := step bad i (hij.le.trans hj)
  let ⟨_,_,h₂,_⟩ := step h₁ j hj
  let a := e₁ j hij.ne'
  by
    have h' := h₂
    rw [a.1,a.2] at h'
    exact h.branch hxy _ _ h'.hu h'.hv h'.slack h'.det

def OrderedTest (r : Index) (a b c : Bool) (i j : ℕ) :=
  ∀ u ∈ domain a, ∀ v ∈ domain b, ∀ w ∈ domain c,
    0 ≤ Bern.det u v w →
      Shared.Array.args ((Code.span a).coord u) ((Code.span b).coord v) ((Code.span c).coord w) i ≤
      Shared.Array.args ((Code.span a).coord u) ((Code.span b).coord v) ((Code.span c).coord w) j →
    Prices.floorVal (Prices.offers r) ≤ estimate r a b c u v w

theorem ordered_test {r : Index} {a b c : Bool} {i j d q X x y : ℕ}
    (hg : Shared.Geometry a b c (determinant a b c) Shared.unitD)
    (hp : (pack q X x).Verified) (ht : Three i j x y)
    (hij : i < j) (hj : j ≤ 2) (hy : y = (determinant a b c).narrow)
    (hpos : 0 < d) (he : (Code.program r a b c).agreesR wide X d = true) :
    OrderedTest r a b c i j :=
  fun u hu v hv w hw hd ho =>
    let ⟨hc,wa,wb,wc,ha⟩ := hg.cone
    let ⟨hu',eu⟩ := Bern.Span.param wa (Code.span_in hu)
    let ⟨hv',ev⟩ := Bern.Span.param wb (Code.span_in hv)
    let ⟨hw',ew⟩ := Bern.Span.param wc (Code.span_in hw)
    let p := (Code.span a).coord u
    let t := (Code.span b).coord v
    let s := (Code.span c).coord w
    let V := Shared.Array.args p t s
    let W := fun z => 1-V z
    let hV : ∀ z, 0 ≤ V z := fun z => by
      unfold V Shared.Array.args
      split_ifs <;> first | exact hu'.1 | exact hv'.1 | exact hw'.1
    let hW : ∀ z, 0 ≤ W z := fun z => sub_nonneg.mpr
      (by unfold V Shared.Array.args; split_ifs <;> first | exact hu'.2 | exact hv'.2 | exact hw'.2)
    let hD := Bern.negDet_le hc ha (x := p) (y := t) (z := s)
      (by dsimp only [p,t,s]; rw [eu,ev,ew]; exact hd)
    let hG : Bad thin (determinant a b c).narrow W V false :=
      Shared.Array.witness hg.table p t s hu' hv' hw' false hD (fun e => by contradiction)
    let hval : 0 ≤ pEval wide X p t s :=
      le_of_not_gt fun h =>
        let hX : Bad thin x W V true := Shared.Array.witness hp p t s hu' hv' hw' true h.le (fun _ => h)
        ht.impossible hij hj ho ⟨hW,hV,hX,hy.symm ▸ hG⟩
    have h₀ := div_nonneg hval (Nat.cast_nonneg (α := ℝ) d)
    have h₁ := h₀.trans_eq (R.agreesR_sound hpos he p t s).symm
    sub_nonneg.mp (by simpa only [Code.program_val,p,t,s,eu,ev,ew] using h₁)

theorem single_case {r : Index} (h : OrderedTest r false false true 0 1) :
    TripleCheck r false false true :=
  fun u hu v hv w hw hd =>
    if h' : u ≤ v then h u hu v hv w hw hd (coord_mono (a:=false) h')
    else
      have he : estimate r false false true u v w = estimate r false false true v u w := by
        rw [estimate,estimate,mixed_swap r false false u v]
        ring
      have hg : 0 ≤ Bern.det v u w := by unfold Bern.det; linarith only [hd]
      (h v hv u hu w hw hg (coord_mono (a:=false) (le_of_not_ge h'))).trans_eq he.symm

theorem double_case {r : Index} (h : OrderedTest r false true true 1 2) :
    TripleCheck r false true true :=
  fun u hu v hv w hw hd =>
    if h' : v ≤ w then h u hu v hv w hw hd (coord_mono (a:=true) h')
    else
      have he : estimate r false true true u v w = estimate r false true true u w v := by
        rw [estimate,estimate,mixed_swap r true true v w]
        ring
      have hg : 0 ≤ Bern.det u w v := by unfold Bern.det; linarith only [hd]
      (h u hu w hw v hv hg (coord_mono (a:=true) (le_of_not_ge h'))).trans_eq he.symm

theorem single_checked {r : Index} {d q X x y : ℕ}
    (hp : (pack q X x).Verified) (ht : Three 0 1 x y)
    (hy : y = (determinant false false true).narrow)
    (hpos : 0 < d) (he : (Code.program r false false true).agreesR wide X d = true) :
    TripleCheck r false false true :=
  single_case (ordered_test Shared.single hp ht (by decide) (by decide) hy hpos he)

theorem double_checked {r : Index} {d q X x y : ℕ}
    (hp : (pack q X x).Verified) (ht : Three 1 2 x y)
    (hy : y = (determinant false true true).narrow)
    (hpos : 0 < d) (he : (Code.program r false true true).agreesR wide X d = true) :
    TripleCheck r false true true :=
  double_case (ordered_test Shared.double hp ht (by decide) (by decide) hy hpos he)

#print axioms single_checked
#print axioms double_checked
end Thomson18.Histogram.Mixed

