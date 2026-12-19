import T18.DrawingCountFour
import T18.DrawingCountProofwidemd0
import T18.DrawingCountProofwidemd1

/-! The four supported weight tests are now all checked. -/
namespace Thomson18.DrawingCounts.Triple
open Crossing

structure LeftPair : Prop where
  hv2 : Trial.test .hv false true true
  hvm2 : Trial.test .hvm false true true

theorem closePair (p : LeftPair) : LeftFour :=
  ⟨p.hv2, p.hvm2, Bern.Countwidemd0.checked, Bern.Countwidemd1.checked⟩

#print axioms closePair
end Thomson18.DrawingCounts.Triple
