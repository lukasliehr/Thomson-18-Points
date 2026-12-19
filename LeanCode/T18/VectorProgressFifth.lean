import T18.VectorProgressFourth
import T18.VectorFullFifth

noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.Progress.FifthBlocks
open Queue
set_option Elab.async false

def enrolled := FourthBlocks.enrolled ++ FullFifth.blocks
theorem accepted : Ready enrolled := join FourthBlocks.accepted FullFifth.paid
abbrev Left := Vector.Remaining enrolled Progress.known

theorem five (h : Left) (hc : ∀ X, Competitive X → Cover.Constraints X) :
    FactorChecks census 5 :=
  discharge accepted Progress.combined h hc

#print axioms accepted
#print axioms five
end Thomson18.Whole.Factor.Permute.Vector.Progress.FifthBlocks
