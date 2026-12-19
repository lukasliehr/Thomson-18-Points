import T18.VectorProgressSeven
import T18.VectorFullEight

noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.Progress.EightBlocks
open Queue
set_option Elab.async false

def enrolled := SevenBlocks.enrolled ++ FullEight.blocks
theorem accepted : Ready enrolled := join SevenBlocks.accepted FullEight.paid
abbrev Left := Vector.Remaining enrolled Progress.known

theorem five (h : Left) (hc : ∀ X, Competitive X → Cover.Constraints X) :
    FactorChecks census 5 :=
  discharge accepted Progress.combined h hc

#print axioms accepted
#print axioms five
end Thomson18.Whole.Factor.Permute.Vector.Progress.EightBlocks
