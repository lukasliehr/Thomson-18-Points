import T18.VectorProgressNine
import T18.VectorFullTen

noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.Progress.TenBlocks
open Queue
set_option Elab.async false

def enrolled := NineBlocks.enrolled ++ FullTen.blocks
theorem accepted : Ready enrolled := join NineBlocks.accepted FullTen.paid
abbrev Left := Vector.Remaining enrolled Progress.known

theorem five (h : Left) (hc : ∀ X, Competitive X → Cover.Constraints X) :
    FactorChecks census 5 :=
  discharge accepted Progress.combined h hc

#print axioms accepted
#print axioms five
end Thomson18.Whole.Factor.Permute.Vector.Progress.TenBlocks
