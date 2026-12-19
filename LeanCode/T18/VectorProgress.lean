import T18.VectorUnion
import T18.PermLedger
import T18.SweepMore

/-! Combine full blocks and priced keys. The high-precision permutation
proofs retain the one successful record lost under coarser rounding. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.Progress
open FamilyGroup Queue
set_option Elab.async false

theorem fine : Vector.Done switched :=
  fun g hg dom X hx hy => hx.2.2.not_gt (trials g hg hx.1 (dom X hx) hy)

theorem extra : Vector.Done KronBatch.Bulk.keys :=
  of_staged fun _ => KronBatch.Bulk.covered

def known := initialKeys ++ (switched ++ KronBatch.Bulk.keys)

theorem combined : Vector.Done known := together initialDone (together fine extra)

abbrev Left := Vector.Remaining Mixed.closed known

theorem five (h : Left) (hc : ∀ X, Competitive X → Cover.Constraints X) :
    FactorChecks census 5 :=
  discharge Mixed.full combined h hc

#print axioms fine
#print axioms combined
#print axioms five
end Thomson18.Whole.Factor.Permute.Vector.Progress
