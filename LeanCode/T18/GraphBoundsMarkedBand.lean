import T18.GraphBoundsMarkedExact
import T18.GraphBoundsMarkedUpper
import T18.GraphBoundsMarkedLower

/-! A full common box for the 0.37 to 0.39 interpolation band. -/
noncomputable section
namespace Thomson18.Marked.Special
open Cell

theorem common14 : Band 14 15 := proved valid14 valid15 lower14 upper14
#print axioms common14

theorem CorrectNine.folded (d : CorrectNine) : Folded :=
  CorrectTen.folded ⟨d,lower14,upper14⟩

#print axioms CorrectNine.folded
end Thomson18.Marked.Special

/-! Explicit numerical debt after checking interval 14. -/
namespace Thomson18.Marked.Special.Exterior
open Box12 Crossing
structure OtherCommon : Prop where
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


theorem OtherCommon.checked (h : OtherCommon) : CommonChecks :=
  ⟨h.low8,h.high8,
    h.low9,h.high9,
    h.low10,h.high10,
    h.low11,h.high11,
    h.low12,h.high12,
    h.low13,h.high13,
    h.low15,h.high15,
    h.low16,h.high16,
    h.low17,h.high17,
    lower14,upper14⟩

structure NumericNine : Prop where
  unary : Unary
  lateral : Lateral
  common : OtherCommon

theorem NumericNine.folded (h : NumericNine) : Cell.Folded :=
  Numeric.folded ⟨h.unary,h.lateral,h.common.checked⟩

#print axioms NumericNine.folded
end Thomson18.Marked.Special.Exterior
