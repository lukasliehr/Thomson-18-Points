import T18.MarkedBoxRepresentation
import T18.MarkedBoxShared

/-! The one shared mixed approximation for the −0.08 endpoint is exact. -/
namespace Thomson18.Marked.Box12.Small
noncomputable section

theorem mixed_bound (x y z : ℝ) :
    Code.Mixed 4 x y z = CAP.Bernstein.pEval shape data x y z / (scale:ℝ) :=
  Code.mixed_repr 4 (P := shape) (d := scale) (data := data)
    (by decide +kernel) agreed x y z

#print axioms mixed_bound
end
end Thomson18.Marked.Box12.Small
