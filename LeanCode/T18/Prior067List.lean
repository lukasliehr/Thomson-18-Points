import T18.FamilyPilotSet
import T18.CohortBatch

/-! Seven independent families at the original 18-hist5 block 26.
The slot lists come directly from the previously verified records. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.Prior.B067K2
open FamilyGroup
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 20000000

noncomputable def b := blocks67.getD 2 ⟨0,0,0⟩
noncomputable def old :=
  (Pilot.B3.idx ++
    (Pilot.B4.idx ++
    (KronBatch.Cohort.B6.idx ++
    (KronBatch.Cohort.B7.idx ++
    (KronBatch.Cohort.B8.idx ++
    (KronBatch.Cohort.B9.idx ++
    KronBatch.Cohort.B10.idx))))))

theorem earlier : old.length = 332 := by decide +kernel
#print axioms earlier
end Thomson18.Whole.Factor.Permute.Vector.Prior.B067K2
