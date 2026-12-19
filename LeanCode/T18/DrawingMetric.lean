import T18.DrawingChain
import T18.DrawingSpan

/-! Connectivity of every four common neighbours, directly from the cap
and exclusion of mixed crossings. -/

noncomputable section
namespace Thomson18.Drawing
open scoped RealInnerProductSpace
open Thomson18.DrawingCounts Thomson18.Crossing Lens

variable {Y : Configuration}

theorem no_meeting (hc : Noncrossing Y) {u v i j : Label}
    (huv : u ≠ v) (hij : i ≠ j) (hi : Adj Y u i ∧ Adj Y v i)
    (hj : Adj Y u j ∧ Adj Y v j) : ¬ Meets (Y u) (Y i) (Y v) (Y j) :=
  have ha := mem_neighbors.mp hi.1
  have hb := mem_neighbors.mp hi.2
  have h₁ := mem_neighbors.mp hj.1
  have h₂ := mem_neighbors.mp hj.2
  fun ⟨a,b,l,r,h⟩ => hc u i v j ha.1.symm h₂.1.symm huv h₁.1.symm hb.1 hij
    (le_trans (by norm_num : (0.35:ℝ) ≤ 0.37) ha.2) h₂.2 a b l r h

theorem four_connected (ha : Admissible Y)
    (cap : ∀ i j, i ≠ j → ⟪Y i,Y j⟫ ≤ 744/1000)
    (hn : Noncrossing Y) : FourConnected Y :=
  fun u v huv hne s hs hm =>
    have ht : ⟪Y u,Y v⟫ < 0.37 := lt_of_not_ge fun h =>
      hne (mem_neighbors.mpr ⟨huv.symm,h⟩)
    have upper (i j : Label) (h : i ≠ j) : ⟪Y i,Y j⟫ ≤ 0.744 :=
      (cap i j h).trans (by norm_num)
    have inside (i : Label) (h : i ∈ s) : Inside (Y u) (Y v) (Y i) :=
      have l := mem_neighbors.mp (hm i h).1
      have r := mem_neighbors.mp (hm i h).2
      ⟨ha.2 _,ha.2 _,ha.2 _,⟨l.2,upper _ _ l.1.symm⟩,⟨r.2,upper _ _ r.1.symm⟩,ht⟩
    have dist (i) (hi : i ∈ s) (j) (hj : j ∈ s) (hij : i ≠ j) :=
      (inside i hi).dist (inside j hj) (no_meeting hn huv hij (hm _ hi) (hm _ hj))
        (no_meeting hn huv hij.symm (hm _ hj) (hm _ hi)) (upper i j hij)
    connected_by_span hs (fun i => coord (Y u) (Y v) (Y i))
      (fun i hi => (inside i hi).abs_coord)
      (fun i hi j hj hij =>
        have same := upper i j hij
        have gap := (inside i hi).near (inside j hj) same
        have gap' := (inside i hi).rev.near (inside j hj).rev same
        by linarith only [dist i hi j hj hij,gap,gap'])
      (fun i hi j hj hij nonedge =>
        have other : ⟪Y i,Y j⟫ < 0.37 := lt_of_not_ge fun h =>
          nonedge (mem_neighbors.mpr ⟨hij.symm,h⟩)
        have gap := (inside i hi).far (inside j hj) other
        have gap' := (inside i hi).rev.far (inside j hj).rev other
        by linarith only [dist i hi j hj hij,gap,gap'])

end Thomson18.Drawing
