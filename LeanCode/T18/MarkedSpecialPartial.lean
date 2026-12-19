import T18.GraphBoundsMarkedExact
import T18.GraphBoundsMarkedUpper

/-! Retain the nineteen unproved common comparisons. The corrected
upper bound on the fourteenth band comes directly from its checked
Gram expansion. The unary and exterior inputs are unchanged. -/
noncomputable section
namespace Thomson18.Marked.Special.Exterior
open Box12 Crossing
set_option Elab.async false

structure Nineteen : Prop where
  low8 : checked 8 9 18 (smallRoot 8 9 panel8 panel9) lowerCut8 = true
  high8 : checked 8 9 14 (largeRoot 8 9 panel8 panel9) upperCut8 = true
  low9 : checked 9 10 18 (smallRoot 9 10 panel9 panel10) lowerCut9 = true
  high9 : checked 9 10 14 (largeRoot 9 10 panel9 panel10) upperCut9 = true
  low10 : checked 10 11 18 (smallRoot 10 11 panel10 panel11) lowerCut10 = true
  high10 : checked 10 11 14 (largeRoot 10 11 panel10 panel11) upperCut10 = true
  low11 : checked 11 12 18 (smallRoot 11 12 panel11 panel12) lowerCut11 = true
  high11 : checked 11 12 14 (largeRoot 11 12 panel11 panel12) upperCut11 = true
  low12 : checked 12 13 18 (smallRoot 12 13 panel12 panel13) lowerCut12 = true
  high12 : checked 12 13 14 (largeRoot 12 13 panel12 panel13) upperCut12 = true
  low13 : checked 13 14 18 (smallRoot 13 14 panel13 panel14) lowerCut13 = true
  high13 : checked 13 14 14 (largeRoot 13 14 panel13 panel14) upperCut13 = true
  low15 : checked 15 16 18 (smallRoot 15 16 panel15 panel16) lowerCut15 = true
  high15 : checked 15 16 14 (largeRoot 15 16 panel15 panel16) upperCut15 = true
  low16 : checked 16 17 18 (smallRoot 16 17 panel16 panel17) lowerCut16 = true
  high16 : checked 16 17 14 (largeRoot 16 17 panel16 panel17) upperCut16 = true
  low17 : checked 17 18 18 (smallRoot 17 18 panel17 panel18) lowerCut17 = true
  high17 : checked 17 18 14 (largeRoot 17 18 panel17 panel18) upperCut17 = true
  low14 : checked 14 15 18 (smallRoot 14 15 panel14 panel15) lowerCut14 = true

structure AfterUpper : Prop where
  unary : Unary
  lateral : Lateral
  common : Nineteen

theorem Nineteen.all (d : Nineteen) : CommonChecks :=
  ⟨d.low8,
   d.high8,
   d.low9,
   d.high9,
   d.low10,
   d.high10,
   d.low11,
   d.high11,
   d.low12,
   d.high12,
   d.low13,
   d.high13,
   d.low15,
   d.high15,
   d.low16,
   d.high16,
   d.low17,
   d.high17,
   d.low14,
   upper14⟩

theorem AfterUpper.numeric (h : AfterUpper) : Numeric :=
  ⟨h.unary,h.lateral,h.common.all⟩

theorem AfterUpper.folded (h : AfterUpper) : Cell.Folded := h.numeric.folded

#print axioms Nineteen.all
#print axioms AfterUpper.numeric
#print axioms AfterUpper.folded
end Thomson18.Marked.Special.Exterior
