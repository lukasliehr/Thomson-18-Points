import T18.HistogramWitness

/-! Computational discharge of all radial constraints. -/
noncomputable section
namespace Thomson18.Histogram
open scoped RealInnerProductSpace Classical
open Finset CAP.Wsos CAP.ThreePoint Labelled DrawingCounts DrawingCounts.Triple Crossing

namespace Uni
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

def ValidRecord (r : Index) :=
  ∀ a k, (witness r a k).valid a (residual r a k) = true

instance (r : Index) : Decidable (ValidRecord r) := by
  unfold ValidRecord
  infer_instance

/-- Each per-record check verifies both edge classes and all three comparisons. -/
theorem valid_record : ∀ r : Index, ValidRecord r := by
  intro r
  fin_cases r <;> decide +kernel

theorem checked (r : Index) (a : Bool) : RadialCheck r a :=
  radial (witness r a) (valid_record r a)

end Uni

structure TripleChecks : Prop where
  t0 : ∀ r, TripleCheck r false false false
  t1 : ∀ r, TripleCheck r false false true
  t2 : ∀ r, TripleCheck r false true true
  t3 : ∀ r, TripleCheck r true true true

theorem TripleChecks.checks (h : TripleChecks) : Checks :=
  fun r => ⟨Uni.checked r,h.t0 r,h.t1 r,h.t2 r,h.t3 r⟩

#print axioms Uni.checked
#print axioms TripleChecks.checks

end Thomson18.Histogram

