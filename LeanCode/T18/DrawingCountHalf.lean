import T18.DrawingCountThree
import T18.DrawingCountProofwidemd2
import T18.DrawingCountProofgm2
import T18.DrawingCountProofgm1
import T18.DrawingCountProofhv1
import T18.DrawingCountProofhv0

/-! The unproved tests are ordinary fields, one per remaining
certificate and triple contact count. -/
noncomputable section
namespace Thomson18.DrawingCounts.Triple
open Crossing
structure LeftHalf : Prop where
  dH0 : Trial.test .dH false false false
  dH1 : Trial.test .dH false false true
  dH2 : Trial.test .dH false true true
  gm0 : Trial.test .gm false false false
  hv2 : Trial.test .hv false true true
  hvm0 : Trial.test .hvm false false false
  hvm1 : Trial.test .hvm false false true
  hvm2 : Trial.test .hvm false true true
  widemd0 : Trial.test .widemd false false false
  widemd1 : Trial.test .widemd false false true

theorem closeHalf (p : LeftHalf) : ∀ s, SparseSigns s
  | .dH => ⟨p.dH0, p.dH1, p.dH2⟩
  | .gm => ⟨p.gm0, Bern.Countgm1.checked, Bern.Countgm2.checked⟩
  | .hv => ⟨Bern.Counthv0.checked, Bern.Counthv1.checked, p.hv2⟩
  | .hvm => ⟨p.hvm0, p.hvm1, p.hvm2⟩
  | .widemd => ⟨p.widemd0, p.widemd1, Bern.Countwidemd2.checked⟩

#print axioms closeHalf
end Thomson18.DrawingCounts.Triple
