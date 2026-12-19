import T18.OrderedStreamSound
import T18.OrderedJobs.B074K3.Result
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.B074K3
open Queue
set_option Elab.async false
set_option maxRecDepth 50000

theorem known (hc : ∀ X, Competitive X → Cover.Constraints X) :
    Done (keys unit) := done hc (u := unit) paid
#print axioms known

theorem ready (hc : ∀ X, Competitive X → Cover.Constraints X) :
    Ready [params.b] := Vector.chunk (complete hc (u := unit) full)
#print axioms ready
end Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch.B074K3
