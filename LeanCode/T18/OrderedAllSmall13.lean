import T18.OrderedAllFour
import T18.OrderedPrime
import T18.OrderedNorth
import T18.OrderedEast
import T18.OrderedWest
import T18.OrderedUpper
import T18.OrderedCentral
import T18.OrderedLate
import T18.OrderedMiddle
import T18.OrderedBroad
import T18.OrderedSmall01
import T18.OrderedSmall02
import T18.OrderedSmall03
import T18.OrderedSmall04
import T18.OrderedSmall05
import T18.OrderedSmall06
import T18.OrderedSmall07
import T18.OrderedSmall08
import T18.OrderedSmall09
import T18.OrderedSmall10
import T18.OrderedSmall11
import T18.OrderedSmall12
import T18.OrderedSmall13

/-! Combine exact-grid replacements with the earlier common-grid proof.
Only the remaining cases of C11 require integer price witnesses. -/
noncomputable section
namespace Thomson18.Ordered.Regrid.AllSmall13

def included : List Key := (ExactSmall13.included ++ (ExactSmall12.included ++ (ExactSmall11.included ++ (ExactSmall10.included ++ (ExactSmall09.included ++ (ExactSmall08.included ++ (ExactSmall07.included ++ (ExactSmall06.included ++ (ExactSmall05.included ++ (ExactSmall04.included ++ (ExactSmall03.included ++ (ExactSmall02.included ++ (ExactSmall01.included ++ (ExactBroad.included ++ (ExactMiddle.included ++ (ExactLate.included ++ (ExactCentral.included ++ (ExactUpper.included ++ (ExactWest.included ++ (ExactEast.included ++ (ExactNorth.included ++ (ExactPrime.included ++ Regrid.AllFour.included))))))))))))))))))))))
theorem ok : Verified included := (Regrid.AllFour.join ExactSmall13.verified (Regrid.AllFour.join ExactSmall12.verified (Regrid.AllFour.join ExactSmall11.verified (Regrid.AllFour.join ExactSmall10.verified (Regrid.AllFour.join ExactSmall09.verified (Regrid.AllFour.join ExactSmall08.verified (Regrid.AllFour.join ExactSmall07.verified (Regrid.AllFour.join ExactSmall06.verified (Regrid.AllFour.join ExactSmall05.verified (Regrid.AllFour.join ExactSmall04.verified (Regrid.AllFour.join ExactSmall03.verified (Regrid.AllFour.join ExactSmall02.verified (Regrid.AllFour.join ExactSmall01.verified (Regrid.AllFour.join ExactBroad.verified (Regrid.AllFour.join ExactMiddle.verified (Regrid.AllFour.join ExactLate.verified (Regrid.AllFour.join ExactCentral.verified (Regrid.AllFour.join ExactUpper.verified (Regrid.AllFour.join ExactWest.verified (Regrid.AllFour.join ExactEast.verified (Regrid.AllFour.join ExactNorth.verified (Regrid.AllFour.join ExactPrime.verified Regrid.AllFour.ok))))))))))))))))))))))
def Outstanding := Missing included
theorem discharge (h : Outstanding) : Exceptions := reduce ok h

#print axioms ok
#print axioms discharge
end Thomson18.Ordered.Regrid.AllSmall13
