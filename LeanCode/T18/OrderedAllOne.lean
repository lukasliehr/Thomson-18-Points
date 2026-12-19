import T18.OrderedWideAA
import T18.OrderedWideAB

namespace Thomson18.Ordered.Regrid.AllOne
noncomputable section

theorem join {xs ys : List Key} (ha : Verified xs) (hb : Verified ys) :
    Verified (xs ++ ys) :=
  fun x h => (List.mem_append.mp h).elim (ha x) (hb x)

def included : List Key := (WideAB.proven ++ (WideAA.proven ++ Regrid.proven))
theorem ok : Verified included := (join WideAB.verified (join WideAA.verified Regrid.verified))
def Outstanding := Missing included
theorem discharge (h : Outstanding) : Exceptions := reduce ok h
#print axioms discharge

end
end Thomson18.Ordered.Regrid.AllOne
