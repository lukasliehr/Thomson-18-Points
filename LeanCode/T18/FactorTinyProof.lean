import T18.FactorTinyScore
import T18.FactorLookup
import T18.PriceMatrix

/-! Soundness from the graph6 key to the real Coulomb energy. Abstract the
packed matrix before reasoning about the inequalities on its fields. -/
noncomputable section
namespace Thomson18.Tiny
open Queue Prices
set_option maxRecDepth 4096
set_option maxHeartbeats 210000
set_option Elab.async false

theorem graph_wire (g : ℕ) : PriceMatrix.graph g = Wires.run Wires.code g :=
  congrArg (fun code => Wires.run code g) (show PriceCore.code = Wires.code from rfl)

theorem degree_row (a : ℕ) (i : Vertex) :
    PriceCore.dv a i.val = Cover.deg (fun k l : Vertex => adjacent a k l = true) i :=
  PriceScan.deg_eq a i

theorem deg_eq {g : ℕ} {X : Configuration} (hg : Realizes X g) (i : Label) :
    PriceCore.dv (PriceMatrix.graph g) i.val = DrawingCounts.degree X i :=
  have he : (fun a b : Vertex => adjacent (Wires.run Wires.code g) a b = true) = Contact X :=
    funext fun a => funext fun b => propext <|
      (congrArg (· = true) (Wires.unpacked g a b)).to_iff.trans (hg a b)
  calc
    _ = PriceCore.dv (Wires.run Wires.code g) i.val := congrArg (fun a => PriceCore.dv a i.val) (graph_wire g)
    _ = _ := (degree_row (Wires.run Wires.code g) i).trans
      ((congrArg (fun H => Cover.deg H i) he).trans (Cover.deg_eq X i))

theorem class_sub (t : ℕ) : index (t-868) = Nat.sub t 868 := by
  simp only [index,Nat.sub_eq]

theorem class_step (C : ℕ) (i j : Label) :
    index (family C i j) = Nat.sub (CAP.slot 19 C (18*i.val+j.val)) 868 :=
  class_sub (CAP.slot 19 C (18*i.val+j.val))

theorem class_exact {g : ℕ} {X : Configuration} (hg : Realizes X g)
    (hd : DrawingCounts.Degrees X) (i j : Label) :
    index (family (PriceMatrix.pricing g) i j) = bins true X i j :=
  let hl : 8 ≤ PriceCore.dv (PriceMatrix.graph g) i.val + PriceCore.dv (PriceMatrix.graph g) j.val :=
    (Nat.add_le_add (hd.lower i) (hd.lower j)).trans_eq
      (congrArg₂ (· + ·) (deg_eq hg i).symm (deg_eq hg j).symm)
  (class_step _ i j).trans ((PriceMatrix.price_key g i j hl).trans
    (congrFun (congrFun (Correction.indices hg) i) j))

theorem generic {B : Bank} (hb : 0 < B.size) (hc : Certified B)
    (C n m : ℕ) {X : Configuration} (hx : Competitive X) (hs : Cover.Constraints X)
    (hd : DrawingCounts.Degrees X)
    (hk : ∀ i j, index (family C i j) = bins true X i j)
    (hr : accepted (trace (gram n 18)+trace (gram m 9)) (values B C (joint n m)) = true) :
    False :=
  let ht := hs.separated.scene hx.1 hs.mixed hx.2.2
  let he := hs.separated.geometric hx.1 hs.mixed hx.2.2
  let hcov := Prices.covered true hx.1 hd ht he
  let hh := apply_result B C n m hr
  have hv : ∀ i j, i < j → Correction.Bound (columns 0) (bins true X i j)
      (dot n 18 i j) (dot m 9 i j) (amounts B C n m i j) :=
    fun i j hij => (congrArg (fun k => Correction.Bound (columns 0) k (dot n 18 i j)
      (dot m 9 i j) (amounts B C n m i j)) (hk i j)).mp (bound hb hc C n m i j (hh.1 i j hij))
  hx.2.2.not_gt (reject hx.1 hs.trial hcov n m (amounts B C n m) 0 hv hh.2)

theorem sound {B : Bank} (hb : 0 < B.size) (hc : Certified B)
    {g n m : ℕ} (hr : run B g n m = true)
    {X : Configuration} (hx : Competitive X) (hs : Cover.Constraints X) (hg : Realizes X g) :
    False :=
  let hd := DrawingCounts.valid_degrees hs.valence.poles hx.2.2
  generic hb hc (PriceMatrix.pricing g) n m hx hs hd (class_exact hg hd)
    ((run_eq B g n m).symm.trans hr)

#print axioms sound
end Thomson18.Tiny

