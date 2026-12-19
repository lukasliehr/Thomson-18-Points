import T18.AnchorsGapRow0
import T18.AnchorsGapRow1
import T18.AnchorsGapRow2
import T18.AnchorsGapRow3
import T18.AnchorsGapRow4
import T18.AnchorsGapRow5
import T18.AnchorsGapRow6
import T18.AnchorsGapRow7
import T18.AnchorsGapRow8
import T18.AnchorsGapRow9
import T18.AnchorsGapRow10
import T18.AnchorsGapRow11
import T18.AnchorsGapRow12
import T18.AnchorsGapRow13
import T18.AnchorsFreeClosed

/-! # C02. The fourteen common-free bands with the Cauchy guard -/
namespace Thomson18.Anchors

theorem guardedChecks : GuardedChecks :=
  ⟨Gap0.row,
    Gap1.row,
    Gap2.row,
    Gap3.row,
    Gap4.row,
    Gap5.row,
    Gap6.row,
    Gap7.row,
    Gap8.row,
    Gap9.row,
    Gap10.row,
    Gap11.row,
    Gap12.row,
    Gap13.row⟩

theorem central_closed {X : Configuration}
    (hy : Admissible X) (hs : Gap.Stationary X) (he : energy X ≤ 120.08446745)
    (hc : Marked.Cap X) : Marked.Central X :=
  central_guarded guardedChecks hy hs he hc

#print axioms guardedChecks
#print axioms central_closed
end Thomson18.Anchors
