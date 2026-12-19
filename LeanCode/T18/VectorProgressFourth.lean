import T18.VectorProgressThird
import T18.VectorFullFourth

noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.Progress.FourthBlocks
open Queue
set_option Elab.async false

def enrolled := ThirdBlocks.enrolled ++ FullFourth.blocks
theorem accepted : Ready enrolled := join ThirdBlocks.accepted FullFourth.paid
abbrev Left := Vector.Remaining enrolled Progress.known

theorem five (h : Left) (hc : ∀ X, Competitive X → Cover.Constraints X) :
    FactorChecks census 5 :=
  discharge accepted Progress.combined h hc

#print axioms accepted
#print axioms five
end Thomson18.Whole.Factor.Permute.Vector.Progress.FourthBlocks
