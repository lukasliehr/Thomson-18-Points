import T18.DrawingCountUnidH
import T18.DrawingCountProofdH0
import T18.DrawingCountProofdH1
import T18.DrawingCountProofdH2
import T18.DrawingCountProofdH3
import T18.DrawingCountUnigm
import T18.DrawingCountProofgm0
import T18.DrawingCountProofgm1
import T18.DrawingCountProofgm2
import T18.DrawingCountProofgm3
import T18.DrawingCountUnihv
import T18.DrawingCountProofhv0
import T18.DrawingCountProofhv1
import T18.DrawingCountProofhv2
import T18.DrawingCountProofhv3
import T18.DrawingCountUnihvm
import T18.DrawingCountProofhvm0
import T18.DrawingCountProofhvm1
import T18.DrawingCountProofhvm2
import T18.DrawingCountProofhvm3
import T18.DrawingCountUniwidemd
import T18.DrawingCountProofwidemd0
import T18.DrawingCountProofwidemd1
import T18.DrawingCountProofwidemd2
import T18.DrawingCountProofwidemd3

/-! C05. All radial, root, cone and ordered-class tests for the five affine rows. -/
noncomputable section
namespace Thomson18.DrawingCounts.Triple
open Crossing
open scoped RealInnerProductSpace

theorem proved : ∀ r, Trial.Checks r
  | .dH => ⟨Trial.UdH.verified, Bern.CountdH0.checked, Bern.CountdH1.checked, Bern.CountdH2.checked, Bern.CountdH3.checked⟩
  | .gm => ⟨Trial.Ugm.verified, Bern.Countgm0.checked, Bern.Countgm1.checked, Bern.Countgm2.checked, Bern.Countgm3.checked⟩
  | .hv => ⟨Trial.Uhv.verified, Bern.Counthv0.checked, Bern.Counthv1.checked, Bern.Counthv2.checked, Bern.Counthv3.checked⟩
  | .hvm => ⟨Trial.Uhvm.verified, Bern.Counthvm0.checked, Bern.Counthvm1.checked, Bern.Counthvm2.checked, Bern.Counthvm3.checked⟩
  | .widemd => ⟨Trial.Uwidemd.verified, Bern.Countwidemd0.checked, Bern.Countwidemd1.checked, Bern.Countwidemd2.checked, Bern.Countwidemd3.checked⟩

theorem count_rows {Y : Configuration} (hy : Queue.Competitive Y)
    (hc : ∀ i j, i ≠ j → ⟪Y i,Y j⟫ ≤ 744/1000) : Cover.Affine Y :=
  affine proved hy (fun i j h => (hc i j h).trans (by norm_num))

#print axioms count_rows
end Thomson18.DrawingCounts.Triple
