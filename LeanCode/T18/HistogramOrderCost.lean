import T18.HistogramOrderTree
import T18.HistogramMixedPair

/-! Apply the ordered bisections on any of the three noncontact domains. -/
noncomputable section
namespace Thomson18.Histogram.Order
open CAP.Bernstein Crossing Crossing.Bern
open Shared (determinant)
open Mixed (coord_mono)

def Restricted (r : Index) (j : ℕ) (a b c : Bool) :=
  ∀ u ∈ domain a, ∀ v ∈ domain b, ∀ w ∈ domain c, 0 ≤ Bern.det u v w →
    sorted j (Shared.Array.args ((Code.span a).coord u) ((Code.span b).coord v)
      ((Code.span c).coord w)) →
    Prices.floorVal (Prices.offers r) ≤ estimate r a b c u v w

theorem restricted {r : Index} {a b c : Bool} {j d q X x y : ℕ}
    (hg : Shared.Geometry a b c (determinant a b c) Shared.unitD)
    (hp : (Mixed.pack q X x).Verified)
    (ht : SafeOn j unit x y) (hy : y = (determinant a b c).narrow)
    (hpos : 0 < d) (he : (Code.program r a b c).agreesR Mixed.wide X d = true) :
    Restricted r j a b c :=
  fun u hu v hv w hw hdet ho =>
    let ⟨hc,wa,wb,wc,ha⟩ := hg.cone
    let ⟨hu',eu⟩ := Bern.Span.param wa (Code.span_in hu)
    let ⟨hv',ev⟩ := Bern.Span.param wb (Code.span_in hv)
    let ⟨hw',ew⟩ := Bern.Span.param wc (Code.span_in hw)
    let p := (Code.span a).coord u
    let t := (Code.span b).coord v
    let s := (Code.span c).coord w
    let hD := Bern.negDet_le hc ha (x := p) (y := t) (z := s)
      (by dsimp only [p,t,s]; rw [eu,ev,ew]; exact hdet)
    have hb := position hg.table rfl hy hp ht p t s hu' hv' hw' hD ho
    have h₀ := div_nonneg hb (Nat.cast_nonneg (α := ℝ) d)
    have h₁ := h₀.trans_eq (R.agreesR_sound hpos he p t s).symm
    sub_nonneg.mp (by simpa only [Code.program_val,p,t,s,eu,ev,ew] using h₁)

private theorem unorder {r : Index}
    (h : ∀ u ∈ domain false, ∀ v ∈ domain false, ∀ w ∈ domain false,
      u ≤ v → v ≤ w → 0 ≤ Bern.det u v w →
      Prices.floorVal (Prices.offers r) ≤ estimate r false false false u v w) :
    TripleCheck r false false false :=
  let A := fun u v w => 0 ≤ Bern.det u v w →
    Prices.floorVal (Prices.offers r) ≤ estimate r false false false u v w
  let xy : ∀ u v w, A v u w → A u v w := fun u v w h' hg =>
    let he : Bern.det u v w = Bern.det v u w := by unfold Bern.det; ring
    (h' (hg.trans_eq he)).trans_eq
      (by unfold estimate; rw [mixed_swap r false false v u]; ring)
  let yz : ∀ u v w, A u w v → A u v w := fun u v w h' hg =>
    let he : Bern.det u v w = Bern.det u w v := by unfold Bern.det; ring
    (h' (hg.trans_eq he)).trans_eq
      (by unfold estimate; rw [mixed_swap r false false w v]; ring)
  let ins : ∀ u ∈ domain false, ∀ v ∈ domain false, ∀ w ∈ domain false, u ≤ v → A u v w :=
    fun u hu v hv w hw huv =>
      (le_total v w).elim (h u hu v hv w hw huv) fun hwv =>
        yz u v w ((le_total u w).elim
          (fun huw => h u hu w hw v hv huw hwv)
          (fun hwu => xy u w v (h w hw u hu v hv hwu huv)))
  fun u hu v hv w hw =>
    (le_total u v).elim (ins u hu v hv w hw) fun hvu => xy u v w (ins v hv u hu w hw hvu)


theorem free {r : Index} {d q X x y : ℕ}
    (hp : (Mixed.pack q X x).Verified) (ht : SafeOn 0 unit x y)
    (hy : y = (determinant false false false).narrow)
    (hpos : 0 < d) (he : (Code.program r false false false).agreesR Mixed.wide X d = true) :
    TripleCheck r false false false :=
  unorder fun u hu v hv w hw huv hvw hg =>
    restricted Shared.free hp ht hy hpos he u hu v hv w hw hg
      ⟨fun _ => coord_mono (a:=false) huv, fun _ => coord_mono (a:=false) hvw⟩

theorem single {r : Index} {d q X x y : ℕ}
    (hp : (Mixed.pack q X x).Verified) (ht : SafeOn 1 unit x y)
    (hy : y = (determinant false false true).narrow)
    (hpos : 0 < d) (he : (Code.program r false false true).agreesR Mixed.wide X d = true) :
    TripleCheck r false false true :=
  Mixed.single_case fun u hu v hv w hw hg hle =>
    restricted Shared.single hp ht hy hpos he u hu v hv w hw hg
      ⟨fun _ => hle,fun hn => (hn rfl).elim⟩

theorem double {r : Index} {d q X x y : ℕ}
    (hp : (Mixed.pack q X x).Verified) (ht : SafeOn 2 unit x y)
    (hy : y = (determinant false true true).narrow)
    (hpos : 0 < d) (he : (Code.program r false true true).agreesR Mixed.wide X d = true) :
    TripleCheck r false true true :=
  Mixed.double_case fun u hu v hv w hw hg hle =>
    restricted Shared.double hp ht hy hpos he u hu v hv w hw hg
      ⟨fun hn => (hn rfl).elim,fun _ => hle⟩

#print axioms free
#print axioms single
#print axioms double
end Thomson18.Histogram.Order
