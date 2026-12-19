import T18.OrderedSpanClosed
import T18.VectorPlus
import T18.SpanProof

/-! Add the independently checked held-out sparse corrections to the
available whole-block and pointwise exclusions. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.Hold
open Queue
set_option Elab.async false

def keys := Plus.extraKeys ++ (Tiny.Hold.keys ++ Tiny.SpanSample.keys)
def blocks := MiniBlocks.blocks ++ [OrdinaryTail.actual]
def Left (extra : List Block) : Prop := Remaining (extra ++ blocks) keys

theorem carry {extra : List Block} (ok : Ready extra) (h : Left extra)
    (hc : ∀ X, Competitive X → Cover.Constraints X) : FactorChecks census 5 :=
  discharge (join ok (join MiniBlocks.ready (OrdinaryTail.ready hc)))
    (together (together Progress.combined (Tiny.Ordinary.done hc)) (together (Tiny.Hold.done hc) (Tiny.SpanSample.done hc))) h hc

#print axioms carry
end Thomson18.Whole.Factor.Permute.Vector.Hold
