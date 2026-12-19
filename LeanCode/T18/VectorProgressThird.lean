import T18.VectorProgress
import T18.VectorFullThird

noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.Progress.ThirdBlocks
open Queue
set_option Elab.async false

def enrolled := Mixed.closed ++ FullThird.blocks
theorem accepted : Ready enrolled := join Mixed.full FullThird.paid
abbrev Left := Vector.Remaining enrolled Progress.known

theorem five (h : Left) (hc : ∀ X, Competitive X → Cover.Constraints X) :
    FactorChecks census 5 :=
  discharge accepted Progress.combined h hc

#print axioms accepted
#print axioms five
end Thomson18.Whole.Factor.Permute.Vector.Progress.ThirdBlocks
