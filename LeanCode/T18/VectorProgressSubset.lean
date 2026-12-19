import T18.VectorProgressFifth
import T18.VectorFullSubset

noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.Progress.SubsetBlocks
open Queue
set_option Elab.async false

def enrolled := FifthBlocks.enrolled ++ FullSubset.blocks
theorem accepted : Ready enrolled := join FifthBlocks.accepted FullSubset.paid
abbrev Left := Vector.Remaining enrolled Progress.known

theorem five (h : Left) (hc : ∀ X, Competitive X → Cover.Constraints X) :
    FactorChecks census 5 :=
  discharge accepted Progress.combined h hc

#print axioms accepted
#print axioms five
end Thomson18.Whole.Factor.Permute.Vector.Progress.SubsetBlocks
