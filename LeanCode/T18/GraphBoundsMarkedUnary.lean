import T18.GraphBoundsMarkedUpper
import T18.GraphBoundsMarkedExact
import T18.GraphBoundsMarkedAxesA
import T18.GraphBoundsMarkedAxesB
import T18.GraphBoundsMarkedAxesC
import T18.GraphBoundsMarkedAxesD
import T18.GraphBoundsMarkedAxesE
import T18.GraphBoundsMarkedAxesF

namespace Thomson18.Marked.Special.Exterior

theorem unary : Unary :=
  ⟨P0.model_ok,
    P0.upperPanelOK,
    P0.upperCost,
    P0.lowerPanelOK,
    P1.model_ok,
    P1.upperPanelOK,
    P1.upperCost,
    P1.lowerPanelOK,
    P2.model_ok,
    P2.upperPanelOK,
    P2.upperCost,
    P2.lowerPanelOK,
    P3.model_ok,
    P3.upperPanelOK,
    P3.upperCost,
    P3.lowerPanelOK,
    P4.model_ok,
    P4.upperPanelOK,
    P4.upperCost,
    P4.lowerPanelOK,
    P5.model_ok,
    P5.upperPanelOK,
    P5.upperCost,
    P5.lowerPanelOK,
    P6.model_ok,
    P6.upperPanelOK,
    P6.upperCost,
    P6.lowerPanelOK,
    P7.model_ok,
    P7.upperPanelOK,
    P7.upperCost,
    P7.lowerPanelOK,
    P8.lowerPanelOK,
    P9.lowerPanelOK,
    P10.lowerPanelOK,
    P11.lowerPanelOK,
    P12.lowerPanelOK,
    P13.lowerPanelOK,
    P14.lowerPanelOK,
    P15.lowerPanelOK,
    P16.lowerPanelOK,
    P17.lowerPanelOK,
    P18.lowerPanelOK⟩

structure RemainingCommon : Prop where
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


theorem RemainingCommon.checked (h : RemainingCommon) : CommonChecks :=
  ⟨h.low8,h.high8,
    h.low9,h.high9,
    h.low10,h.high10,
    h.low11,h.high11,
    h.low12,h.high12,
    h.low13,h.high13,
    h.low15,h.high15,
    h.low16,h.high16,
    h.low17,h.high17,
    h.low14,upper14⟩

structure TreesOnly : Prop where
  lateral : Lateral
  common : RemainingCommon

theorem TreesOnly.folded (h : TreesOnly) : Cell.Folded :=
  Numeric.folded ⟨unary,h.lateral,h.common.checked⟩

#print axioms unary
#print axioms TreesOnly.folded
end Thomson18.Marked.Special.Exterior
