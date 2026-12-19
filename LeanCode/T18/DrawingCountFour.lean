import T18.DrawingCountThree
import T18.DrawingCountProofwidemd2
import T18.DrawingCountProofgm2
import T18.DrawingCountProofgm1
import T18.DrawingCountProofhv1
import T18.DrawingCountProofhv0
import T18.DrawingCountProofdH1
import T18.DrawingCountProofhvm1
import T18.DrawingCountProofhvm0
import T18.DrawingCountProofdH0
import T18.DrawingCountProofdH2
import T18.DrawingCountProofgm0

/-! The unproved tests are ordinary fields, one per remaining
certificate and triple contact count. -/
noncomputable section
namespace Thomson18.DrawingCounts.Triple
open Crossing
structure LeftFour : Prop where
  hv2 : Trial.test .hv false true true
  hvm2 : Trial.test .hvm false true true
  widemd0 : Trial.test .widemd false false false
  widemd1 : Trial.test .widemd false false true

theorem closeFour (p : LeftFour) : ∀ s, SparseSigns s
  | .dH => ⟨Bern.CountdH0.checked, Bern.CountdH1.checked, Bern.CountdH2.checked⟩
  | .gm => ⟨Bern.Countgm0.checked, Bern.Countgm1.checked, Bern.Countgm2.checked⟩
  | .hv => ⟨Bern.Counthv0.checked, Bern.Counthv1.checked, p.hv2⟩
  | .hvm => ⟨Bern.Counthvm0.checked, Bern.Counthvm1.checked, p.hvm2⟩
  | .widemd => ⟨p.widemd0, p.widemd1, Bern.Countwidemd2.checked⟩

#print axioms closeFour
end Thomson18.DrawingCounts.Triple
