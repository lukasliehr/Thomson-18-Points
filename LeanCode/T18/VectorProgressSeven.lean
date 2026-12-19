import T18.VectorProgressSix
import T18.VectorFullSeven

noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.Progress.SevenBlocks
open Queue
set_option Elab.async false

def enrolled := SixBlocks.enrolled ++ FullSeven.blocks
theorem accepted : Ready enrolled := join SixBlocks.accepted FullSeven.paid
abbrev Left := Vector.Remaining enrolled Progress.known

theorem five (h : Left) (hc : ∀ X, Competitive X → Cover.Constraints X) :
    FactorChecks census 5 :=
  discharge accepted Progress.combined h hc

#print axioms accepted
#print axioms five
end Thomson18.Whole.Factor.Permute.Vector.Progress.SevenBlocks
