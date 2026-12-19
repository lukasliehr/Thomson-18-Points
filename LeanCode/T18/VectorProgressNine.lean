import T18.VectorProgressEight
import T18.VectorFullNine

noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.Progress.NineBlocks
open Queue
set_option Elab.async false

def enrolled := EightBlocks.enrolled ++ FullNine.blocks
theorem accepted : Ready enrolled := join EightBlocks.accepted FullNine.paid
abbrev Left := Vector.Remaining enrolled Progress.known

theorem five (h : Left) (hc : ∀ X, Competitive X → Cover.Constraints X) :
    FactorChecks census 5 :=
  discharge accepted Progress.combined h hc

#print axioms accepted
#print axioms five
end Thomson18.Whole.Factor.Permute.Vector.Progress.NineBlocks
