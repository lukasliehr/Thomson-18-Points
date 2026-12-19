import T18.DrawingCountUnidH
import T18.DrawingCountUnigm
import T18.DrawingCountUnihv
import T18.DrawingCountUnihvm
import T18.DrawingCountUniwidemd

/-! Close the univariate part of the five affine rows. -/
noncomputable section
namespace Thomson18.DrawingCounts.Triple
open scoped RealInnerProductSpace Classical
open Finset CAP.Wsos CAP.ThreePoint Labelled

open Trial
theorem all_radial : ∀ r : Trial, r.Univariate
  | .dH => UdH.verified
  | .gm => Ugm.verified
  | .hv => Uhv.verified
  | .hvm => Uhvm.verified
  | .widemd => Uwidemd.verified

structure Signs (r : Trial) : Prop where
  t0 : r.test false false false
  t1 : r.test false false true
  t2 : r.test false true true
  t3 : r.test true true true

theorem tests (h : ∀ r, Signs r) (r : Trial) : r.Checks :=
  ⟨all_radial r,(h r).t0,(h r).t1,(h r).t2,(h r).t3⟩

#print axioms all_radial

end Thomson18.DrawingCounts.Triple

