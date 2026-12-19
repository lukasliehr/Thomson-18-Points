import T18.DrawingCountFour
import T18.DrawingCountProofwidemd0

namespace Thomson18.DrawingCounts.Triple
structure LeftThree : Prop where
  hv2 : Trial.test .hv false true true
  hvm2 : Trial.test .hvm false true true
  widemd1 : Trial.test .widemd false false true

theorem toFour (p : LeftThree) : LeftFour :=
  ⟨p.hv2,p.hvm2,Crossing.Bern.Countwidemd0.checked,p.widemd1⟩
#print axioms toFour
end Thomson18.DrawingCounts.Triple
