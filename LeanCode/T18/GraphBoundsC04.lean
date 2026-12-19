import T18.GraphBoundsBills
import T18.GraphBoundsProofSSD
import T18.GraphBoundsProofSXX
import T18.GraphBoundsProofDXX
import T18.GraphBoundsProofXXY
import T18.GraphBoundsProofYYY
import T18.GraphBoundsHigh

/-! C04 mixed crossing. All five degree-24 trivariate sign proofs and
all twelve radial comparisons are checked by the Lean kernel. -/
noncomputable section
namespace Thomson18.Crossing
open Queue
open scoped RealInnerProductSpace

theorem Price.representatives : Price.Representatives :=
  ⟨Bern.CrossSSD.checked,Bern.CrossSXX.checked,Bern.CrossDXX.checked,
    Bern.CrossXXY.checked,Bern.CrossYYY.checked⟩

theorem Price.five_checked : Price.FiveTests := Price.representatives.five

theorem mixed_test {Y : Configuration} (hy : Competitive Y)
    (hc : ∀ i j, i ≠ j → ⟪Y i,Y j⟫ ≤ 744/1000) : MixedTest Y :=
  Price.mixed_of_price Price.radial_checked Price.five_checked hy
    (fun i j h => (hc i j h).trans (by norm_num))

theorem short_arcs {Y : Configuration} (hy : Competitive Y)
    (hc : ∀ i j, i ≠ j → ⟪Y i,Y j⟫ ≤ 744/1000) : Noncrossing Y :=
  noncrossing hy.1 hc (mixed_test hy hc) hy.2.2

theorem geometric_of_marked {Y : Configuration} (hy : Competitive Y)
    (hm : Queue.Marked Y) : Geometric Y :=
  hm.geometric hy.1 (mixed_test hy hm.cap) hy.2.2

#print axioms mixed_test
#print axioms geometric_of_marked
end Thomson18.Crossing
