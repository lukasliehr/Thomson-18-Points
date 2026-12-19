import T18.GapGauge
import T18.GapInteraction

/-! The matrix tested in C16 is the exact form needed in the local gap. -/
namespace Thomson18.LocalMatrix
open scoped RealInnerProductSpace
open Finset Matrix
noncomputable section

/-- Restrict the positive matrix to the rotational gauge and recover
the unordered-pair comparison in the analytic local argument. -/
theorem coercive_of_pos {X : Configuration}
    (h : (H X - (1/50:ℝ) • (1 : Matrix (Fin 54) (Fin 54) ℝ)).PosDef) :
    Gap.Coercive X :=
  fun d hg =>
    (positive_evaluation h d).trans_eq ((gauge_form hg).trans (interaction_form X d))
end
end Thomson18.LocalMatrix

