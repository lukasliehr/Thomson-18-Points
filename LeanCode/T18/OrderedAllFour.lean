import T18.OrderedWideAA
import T18.OrderedWideAB
import T18.OrderedWideAC
import T18.OrderedWideAD
import T18.OrderedWideAE
import T18.OrderedWideAF
import T18.OrderedWideAG
import T18.OrderedWideAH
import T18.OrderedWideAI

namespace Thomson18.Ordered.Regrid.AllFour
noncomputable section

theorem join {xs ys : List Key} (ha : Verified xs) (hb : Verified ys) :
    Verified (xs ++ ys) :=
  fun x h => (List.mem_append.mp h).elim (ha x) (hb x)

def included : List Key := (WideAI.proven ++ (WideAH.proven ++ (WideAG.proven ++ (WideAF.proven ++ (WideAE.proven ++ (WideAD.proven ++ (WideAC.proven ++ (WideAB.proven ++ (WideAA.proven ++ Regrid.proven)))))))))
theorem ok : Verified included := (join WideAI.verified (join WideAH.verified (join WideAG.verified (join WideAF.verified (join WideAE.verified (join WideAD.verified (join WideAC.verified (join WideAB.verified (join WideAA.verified Regrid.verified)))))))))
def Outstanding := Missing included
theorem discharge (h : Outstanding) : Exceptions := reduce ok h
#print axioms discharge

end
end Thomson18.Ordered.Regrid.AllFour
