import T18.VectorProgress
import T18.D5MiniVector
import T18.OrderedTinyBlock

/-! Insert the first complete small-matrix fallback block and the
additional 177 trit certificates and the 841-key block without changing prior enrollment. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.Plus
open Queue
set_option Elab.async false
set_option maxHeartbeats 600000
def extraKeys := Progress.known ++ Tiny.Ordinary.keys
def More (good : List Block) := Remaining (good ++ (MiniBlocks.blocks ++ [OrdinaryTail.actual])) extraKeys
theorem close {good : List Block} (r : Ready good) (h : More good)
    (hc : ∀ X, Competitive X → Cover.Constraints X) :
    FactorChecks census 5 :=
  discharge (join r (join MiniBlocks.ready (OrdinaryTail.ready hc)))
    (together Progress.combined (Tiny.Ordinary.done hc)) h hc

abbrev Left := More Mixed.closed
theorem five (h : Left) (hc : ∀ X, Competitive X → Cover.Constraints X) :
    FactorChecks census 5 :=
  close Mixed.full h hc
#print axioms close
#print axioms five
end Thomson18.Whole.Factor.Permute.Vector.Plus
