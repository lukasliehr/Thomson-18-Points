import T18.VectorHold
import T18.OrderedBulkClosed

/-! A complete ordinary 4-deficit block is covered by three templates,
two small trit checkers and the positive degree-five fallback. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.Ordinary
open Queue
set_option Elab.async false

def cutoff := Hold.blocks ++ [Block225.input]
def Left (extra : List Block) := Remaining (extra ++ cutoff) Hold.keys

theorem apply_all {extra : List Block} (ok : Ready extra) (h : Left extra)
    (hc : ∀ X, Competitive X → Cover.Constraints X) : FactorChecks census 5 :=
  discharge (join ok (join (join MiniBlocks.ready (OrdinaryTail.ready hc)) (Block225.ready hc)))
    (together (together Progress.combined (Tiny.Ordinary.done hc))
      (together (Tiny.Hold.done hc) (Tiny.SpanSample.done hc))) h hc

#print axioms apply_all
end Thomson18.Whole.Factor.Permute.Vector.Ordinary
