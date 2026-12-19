import T18.VectorProgressSubset
import T18.VectorFullSix

noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.Progress.SixBlocks
open Queue
set_option Elab.async false

def enrolled := SubsetBlocks.enrolled ++ FullSix.blocks
theorem accepted : Ready enrolled := join SubsetBlocks.accepted FullSix.paid
abbrev Left := Vector.Remaining enrolled Progress.known

theorem five (h : Left) (hc : ∀ X, Competitive X → Cover.Constraints X) :
    FactorChecks census 5 :=
  discharge accepted Progress.combined h hc

#print axioms accepted
#print axioms five
end Thomson18.Whole.Factor.Permute.Vector.Progress.SixBlocks
