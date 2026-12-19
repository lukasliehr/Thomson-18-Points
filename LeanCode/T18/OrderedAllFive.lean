import T18.OrderedAllFour
import T18.OrderedPrime

/-! Combine exact-grid replacements with the earlier common-grid proof.
Only the remaining cases of C11 require integer price witnesses. -/
noncomputable section
namespace Thomson18.Ordered.Regrid.AllFive

def included : List Key := (ExactPrime.included ++ Regrid.AllFour.included)
theorem ok : Verified included := (Regrid.AllFour.join ExactPrime.verified Regrid.AllFour.ok)
def Outstanding := Missing included
theorem discharge (h : Outstanding) : Exceptions := reduce ok h

#print axioms ok
#print axioms discharge
end Thomson18.Ordered.Regrid.AllFive
