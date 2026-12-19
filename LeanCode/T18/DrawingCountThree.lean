import T18.DrawingCountRadial
import T18.DrawingCountProofdH3
import T18.DrawingCountProofgm3
import T18.DrawingCountProofhv3
import T18.DrawingCountProofhvm3
import T18.DrawingCountProofwidemd3

/-! The three-contact case is independent of the other three masks.
The remaining triple checks each have at least one non-contact. -/
noncomputable section
namespace Thomson18.DrawingCounts.Triple
open Crossing

theorem all_three : ∀ r : Trial, r.test true true true
  | .dH => Bern.CountdH3.checked
  | .gm => Bern.Countgm3.checked
  | .hv => Bern.Counthv3.checked
  | .hvm => Bern.Counthvm3.checked
  | .widemd => Bern.Countwidemd3.checked

structure SparseSigns (r : Trial) : Prop where
  t0 : r.test false false false
  t1 : r.test false false true
  t2 : r.test false true true

theorem signs (h : ∀ r, SparseSigns r) (r : Trial) : Signs r :=
  ⟨(h r).t0,(h r).t1,(h r).t2,all_three r⟩

#print axioms all_three
end Thomson18.DrawingCounts.Triple
