import T18.PriorBridge
import T18.Prior067List

/-! Each earlier family already has its own numerical proof. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.Prior.B067K2
open FamilyGroup
set_option Elab.async false
set_option maxHeartbeats 650000
set_option maxRecDepth 8000

theorem seen : Seen b old :=
  (add (b := b) (core Pilot.B3.ok)
    (add (b := b) (core Pilot.B4.ok)
    (add (b := b) (kron KronBatch.Cohort.B6.ok)
    (add (b := b) (kron KronBatch.Cohort.B7.ok)
    (add (b := b) (kron KronBatch.Cohort.B8.ok)
    (add (b := b) (kron KronBatch.Cohort.B9.ok)
    (kron KronBatch.Cohort.B10.ok)))))))

theorem known : Done (old.map (key b)) := seen
#print axioms known
end Thomson18.Whole.Factor.Permute.Vector.Prior.B067K2
