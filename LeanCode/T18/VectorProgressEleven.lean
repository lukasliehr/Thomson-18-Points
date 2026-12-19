import T18.VectorProgressTen
import T18.VectorFullEleven

noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.Progress.ElevenBlocks
open Queue
set_option Elab.async false

def enrolled := TenBlocks.enrolled ++ FullEleven.blocks
theorem accepted : Ready enrolled := join TenBlocks.accepted FullEleven.paid
abbrev Left := Vector.Remaining enrolled Progress.known

theorem five (h : Left) (hc : ∀ X, Competitive X → Cover.Constraints X) :
    FactorChecks census 5 :=
  discharge accepted Progress.combined h hc

#print axioms accepted
#print axioms five
end Thomson18.Whole.Factor.Permute.Vector.Progress.ElevenBlocks
