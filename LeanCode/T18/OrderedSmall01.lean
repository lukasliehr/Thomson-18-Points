import T18.OrderedBatchBridge
import T18.OrderedSmall01Batch03
import T18.OrderedBroad
import T18.OrderedEastCatalog
import T18.OrderedLateCatalog
import T18.OrderedNorthCatalog
import T18.OrderedPrimeCatalog
import T18.OrderedUpperCatalog
import T18.OrderedWestCatalog

namespace Thomson18.Ordered.ExactSmall01
noncomputable section
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 30000

theorem code40 : Leaf.catalogCheck speed40 (Dynamic.columns col40) = true := by decide +kernel
theorem ok40 : Leaf.ValidTable speed40 (Dynamic.line 993505036 1001524967) (Leaf.readCols (Dynamic.columns col40)) :=
  Dynamic.table code40 rows40

theorem code41 : Leaf.catalogCheck speed41 (Dynamic.columns col41) = true := by decide +kernel
theorem ok41 : Leaf.ValidTable speed41 (Dynamic.line 993505036 1032982216) (Leaf.readCols (Dynamic.columns col41)) :=
  Dynamic.table code41 rows41

theorem code43 : Leaf.catalogCheck speed43 (Dynamic.columns col43) = true := by decide +kernel
theorem ok43 : Leaf.ValidTable speed43 (Dynamic.line 1044098880 1047922933) (Leaf.readCols (Dynamic.columns col43)) :=
  Dynamic.table code43 rows43

theorem code45 : Leaf.catalogCheck speed45 (Dynamic.columns col45) = true := by decide +kernel
theorem ok45 : Leaf.ValidTable speed45 (Dynamic.line 1098659300 1122497217) (Leaf.readCols (Dynamic.columns col45)) :=
  Dynamic.table code45 rows45

theorem code77 : Leaf.catalogCheck speed77 (Dynamic.columns col77) = true := by decide +kernel
theorem ok77 : Leaf.ValidTable speed77 (Dynamic.line 1290993394 1294088075) (Leaf.readCols (Dynamic.columns col77)) :=
  Dynamic.table code77 rows77

theorem code100 : Leaf.catalogCheck speed100 (Dynamic.columns col100) = true := by decide +kernel
theorem ok100 : Leaf.ValidTable speed100 (Dynamic.line 1430652642 1451470629) (Leaf.readCols (Dynamic.columns col100)) :=
  Dynamic.table code100 rows100

theorem code102 : Leaf.catalogCheck speed102 (Dynamic.columns col102) = true := by decide +kernel
theorem ok102 : Leaf.ValidTable speed102 (Dynamic.line 1444421199 1508758630) (Leaf.readCols (Dynamic.columns col102)) :=
  Dynamic.table code102 rows102

theorem code108 : Leaf.catalogCheck speed108 (Dynamic.columns col108) = true := by decide +kernel
theorem ok108 : Leaf.ValidTable speed108 (Dynamic.line 1494382532 1514324653) (Leaf.readCols (Dynamic.columns col108)) :=
  Dynamic.table code108 rows108

theorem code110 : Leaf.catalogCheck speed110 (Dynamic.columns col110) = true := by decide +kernel
theorem ok110 : Leaf.ValidTable speed110 (Dynamic.line 1529802057 1565980312) (Leaf.readCols (Dynamic.columns col110)) :=
  Dynamic.table code110 rows110

theorem code130 : Leaf.catalogCheck speed130 (Dynamic.columns col130) = true := by decide +kernel
theorem ok130 : Leaf.ValidTable speed130 (Dynamic.line 1667952605 1685842785) (Leaf.readCols (Dynamic.columns col130)) :=
  Dynamic.table code130 rows130

theorem code132 : Leaf.catalogCheck speed132 (Dynamic.columns col132) = true := by decide +kernel
theorem ok132 : Leaf.ValidTable speed132 (Dynamic.line 1707238689 1713086088) (Leaf.readCols (Dynamic.columns col132)) :=
  Dynamic.table code132 rows132

theorem code135 : Leaf.catalogCheck speed135 (Dynamic.columns col135) = true := by decide +kernel
theorem ok135 : Leaf.ValidTable speed135 (Dynamic.line 1743911954 1780232823) (Leaf.readCols (Dynamic.columns col135)) :=
  Dynamic.table code135 rows135

theorem code139 : Leaf.catalogCheck speed139 (Dynamic.columns col139) = true := by decide +kernel
theorem ok139 : Leaf.ValidTable speed139 (Dynamic.line 1775721097 1802549699) (Leaf.readCols (Dynamic.columns col139)) :=
  Dynamic.table code139 rows139

theorem code147 : Leaf.catalogCheck speed147 (Dynamic.columns col147) = true := by decide +kernel
theorem ok147 : Leaf.ValidTable speed147 (Dynamic.line 1802549698 1810299814) (Leaf.readCols (Dynamic.columns col147)) :=
  Dynamic.table code147 rows147

theorem code167 : Leaf.catalogCheck speed167 (Dynamic.columns col167) = true := by decide +kernel
theorem ok167 : Leaf.ValidTable speed167 (Dynamic.line 1852345922 1859888550) (Leaf.readCols (Dynamic.columns col167)) :=
  Dynamic.table code167 rows167

theorem code172 : Leaf.catalogCheck speed172 (Dynamic.columns col172) = true := by decide +kernel
theorem ok172 : Leaf.ValidTable speed172 (Dynamic.line 1856547059 1883817132) (Leaf.readCols (Dynamic.columns col172)) :=
  Dynamic.table code172 rows172

theorem code173 : Leaf.catalogCheck speed173 (Dynamic.columns col173) = true := by decide +kernel
theorem ok173 : Leaf.ValidTable speed173 (Dynamic.line 1858627665 1869357323) (Leaf.readCols (Dynamic.columns col173)) :=
  Dynamic.table code173 rows173

theorem valid : ∀ k, ∃ B, Leaf.ValidTable (words k) (Dynamic.line (leftEnds k) (rightEnds k)) B
  | 0 => ⟨_,ExactPrime.ok0⟩
  | 1 => ⟨_,ExactBroad.ok0⟩
  | 2 => ⟨_,ExactPrime.ok1⟩
  | 3 => ⟨_,ExactPrime.ok2⟩
  | 4 => ⟨_,ExactUpper.ok3⟩
  | 5 => ⟨_,ExactWest.ok3⟩
  | 6 => ⟨_,ExactPrime.ok3⟩
  | 7 => ⟨_,ExactBroad.ok4⟩
  | 8 => ⟨_,ExactPrime.ok4⟩
  | 9 => ⟨_,ExactBroad.ok5⟩
  | 10 => ⟨_,ExactUpper.ok6⟩
  | 11 => ⟨_,ExactUpper.ok7⟩
  | 12 => ⟨_,ExactUpper.ok8⟩
  | 13 => ⟨_,ExactNorth.ok5⟩
  | 14 => ⟨_,ExactBroad.ok9⟩
  | 15 => ⟨_,ExactPrime.ok5⟩
  | 16 => ⟨_,ExactPrime.ok6⟩
  | 17 => ⟨_,ExactUpper.ok12⟩
  | 18 => ⟨_,ExactPrime.ok7⟩
  | 19 => ⟨_,ExactUpper.ok14⟩
  | 20 => ⟨_,ExactPrime.ok8⟩
  | 21 => ⟨_,ExactWest.ok10⟩
  | 22 => ⟨_,ExactWest.ok11⟩
  | 23 => ⟨_,ExactUpper.ok16⟩
  | 24 => ⟨_,ExactUpper.ok17⟩
  | 25 => ⟨_,ExactPrime.ok9⟩
  | 26 => ⟨_,ExactPrime.ok10⟩
  | 27 => ⟨_,ExactUpper.ok20⟩
  | 28 => ⟨_,ExactPrime.ok11⟩
  | 29 => ⟨_,ExactPrime.ok12⟩
  | 30 => ⟨_,ExactBroad.ok20⟩
  | 31 => ⟨_,ExactUpper.ok23⟩
  | 32 => ⟨_,ExactPrime.ok13⟩
  | 33 => ⟨_,ExactWest.ok17⟩
  | 34 => ⟨_,ExactPrime.ok14⟩
  | 35 => ⟨_,ExactPrime.ok15⟩
  | 36 => ⟨_,ExactNorth.ok17⟩
  | 37 => ⟨_,ExactNorth.ok19⟩
  | 38 => ⟨_,ExactPrime.ok16⟩
  | 39 => ⟨_,ExactBroad.ok25⟩
  | 40 => ⟨_,ok40⟩
  | 41 => ⟨_,ok41⟩
  | 42 => ⟨_,ExactBroad.ok27⟩
  | 43 => ⟨_,ok43⟩
  | 44 => ⟨_,ExactBroad.ok29⟩
  | 45 => ⟨_,ok45⟩
  | 46 => ⟨_,ExactPrime.ok17⟩
  | 47 => ⟨_,ExactNorth.ok20⟩
  | 48 => ⟨_,ExactNorth.ok21⟩
  | 49 => ⟨_,ExactUpper.ok33⟩
  | 50 => ⟨_,ExactPrime.ok18⟩
  | 51 => ⟨_,ExactWest.ok24⟩
  | 52 => ⟨_,ExactEast.ok23⟩
  | 53 => ⟨_,ExactNorth.ok23⟩
  | 54 => ⟨_,ExactNorth.ok24⟩
  | 55 => ⟨_,ExactPrime.ok19⟩
  | 56 => ⟨_,ExactWest.ok27⟩
  | 57 => ⟨_,ExactUpper.ok37⟩
  | 58 => ⟨_,ExactPrime.ok20⟩
  | 59 => ⟨_,ExactUpper.ok39⟩
  | 60 => ⟨_,ExactUpper.ok40⟩
  | 61 => ⟨_,ExactBroad.ok37⟩
  | 62 => ⟨_,ExactPrime.ok21⟩
  | 63 => ⟨_,ExactUpper.ok42⟩
  | 64 => ⟨_,ExactPrime.ok22⟩
  | 65 => ⟨_,ExactUpper.ok44⟩
  | 66 => ⟨_,ExactPrime.ok23⟩
  | 67 => ⟨_,ExactUpper.ok46⟩
  | 68 => ⟨_,ExactUpper.ok47⟩
  | 69 => ⟨_,ExactWest.ok32⟩
  | 70 => ⟨_,ExactBroad.ok48⟩
  | 71 => ⟨_,ExactPrime.ok24⟩
  | 72 => ⟨_,ExactWest.ok34⟩
  | 73 => ⟨_,ExactPrime.ok25⟩
  | 74 => ⟨_,ExactUpper.ok50⟩
  | 75 => ⟨_,ExactPrime.ok26⟩
  | 76 => ⟨_,ExactBroad.ok54⟩
  | 77 => ⟨_,ok77⟩
  | 78 => ⟨_,ExactUpper.ok52⟩
  | 79 => ⟨_,ExactPrime.ok27⟩
  | 80 => ⟨_,ExactWest.ok38⟩
  | 81 => ⟨_,ExactPrime.ok28⟩
  | 82 => ⟨_,ExactBroad.ok56⟩
  | 83 => ⟨_,ExactUpper.ok55⟩
  | 84 => ⟨_,ExactUpper.ok56⟩
  | 85 => ⟨_,ExactNorth.ok35⟩
  | 86 => ⟨_,ExactUpper.ok58⟩
  | 87 => ⟨_,ExactBroad.ok61⟩
  | 88 => ⟨_,ExactBroad.ok63⟩
  | 89 => ⟨_,ExactUpper.ok59⟩
  | 90 => ⟨_,ExactPrime.ok29⟩
  | 91 => ⟨_,ExactWest.ok41⟩
  | 92 => ⟨_,ExactPrime.ok31⟩
  | 93 => ⟨_,ExactWest.ok43⟩
  | 94 => ⟨_,ExactPrime.ok32⟩
  | 95 => ⟨_,ExactNorth.ok39⟩
  | 96 => ⟨_,ExactUpper.ok64⟩
  | 97 => ⟨_,ExactUpper.ok65⟩
  | 98 => ⟨_,ExactUpper.ok66⟩
  | 99 => ⟨_,ExactUpper.ok68⟩
  | 100 => ⟨_,ok100⟩
  | 101 => ⟨_,ExactPrime.ok33⟩
  | 102 => ⟨_,ok102⟩
  | 103 => ⟨_,ExactBroad.ok74⟩
  | 104 => ⟨_,ExactBroad.ok75⟩
  | 105 => ⟨_,ExactWest.ok46⟩
  | 106 => ⟨_,ExactPrime.ok34⟩
  | 107 => ⟨_,ExactUpper.ok71⟩
  | 108 => ⟨_,ok108⟩
  | 109 => ⟨_,ExactBroad.ok79⟩
  | 110 => ⟨_,ok110⟩
  | 111 => ⟨_,ExactNorth.ok43⟩
  | 112 => ⟨_,ExactPrime.ok35⟩
  | 113 => ⟨_,ExactBroad.ok81⟩
  | 114 => ⟨_,ExactPrime.ok36⟩
  | 115 => ⟨_,ExactPrime.ok37⟩
  | 116 => ⟨_,ExactUpper.ok76⟩
  | 117 => ⟨_,ExactUpper.ok77⟩
  | 118 => ⟨_,ExactUpper.ok78⟩
  | 119 => ⟨_,ExactUpper.ok79⟩
  | 120 => ⟨_,ExactPrime.ok38⟩
  | 121 => ⟨_,ExactNorth.ok48⟩
  | 122 => ⟨_,ExactUpper.ok81⟩
  | 123 => ⟨_,ExactUpper.ok83⟩
  | 124 => ⟨_,ExactUpper.ok84⟩
  | 125 => ⟨_,ExactNorth.ok49⟩
  | 126 => ⟨_,ExactPrime.ok39⟩
  | 127 => ⟨_,ExactPrime.ok40⟩
  | 128 => ⟨_,ExactLate.ok55⟩
  | 129 => ⟨_,ExactPrime.ok41⟩
  | 130 => ⟨_,ok130⟩
  | 131 => ⟨_,ExactPrime.ok42⟩
  | 132 => ⟨_,ok132⟩
  | 133 => ⟨_,ExactUpper.ok92⟩
  | 134 => ⟨_,ExactBroad.ok97⟩
  | 135 => ⟨_,ok135⟩
  | 136 => ⟨_,ExactUpper.ok93⟩
  | 137 => ⟨_,ExactUpper.ok96⟩
  | 138 => ⟨_,ExactUpper.ok97⟩
  | 139 => ⟨_,ok139⟩
  | 140 => ⟨_,ExactUpper.ok98⟩
  | 141 => ⟨_,ExactUpper.ok99⟩
  | 142 => ⟨_,ExactNorth.ok54⟩
  | 143 => ⟨_,ExactBroad.ok103⟩
  | 144 => ⟨_,ExactUpper.ok102⟩
  | 145 => ⟨_,ExactWest.ok58⟩
  | 146 => ⟨_,ExactNorth.ok55⟩
  | 147 => ⟨_,ok147⟩
  | 148 => ⟨_,ExactNorth.ok56⟩
  | 149 => ⟨_,ExactBroad.ok105⟩
  | 150 => ⟨_,ExactEast.ok56⟩
  | 151 => ⟨_,ExactPrime.ok43⟩
  | 152 => ⟨_,ExactNorth.ok58⟩
  | 153 => ⟨_,ExactPrime.ok44⟩
  | 154 => ⟨_,ExactNorth.ok59⟩
  | 155 => ⟨_,ExactPrime.ok45⟩
  | 156 => ⟨_,ExactPrime.ok46⟩
  | 157 => ⟨_,ExactBroad.ok109⟩
  | 158 => ⟨_,ExactPrime.ok47⟩
  | 159 => ⟨_,ExactNorth.ok62⟩
  | 160 => ⟨_,ExactBroad.ok110⟩
  | 161 => ⟨_,ExactWest.ok70⟩
  | 162 => ⟨_,ExactPrime.ok48⟩
  | 163 => ⟨_,ExactUpper.ok110⟩
  | 164 => ⟨_,ExactPrime.ok49⟩
  | 165 => ⟨_,ExactWest.ok73⟩
  | 166 => ⟨_,ExactPrime.ok50⟩
  | 167 => ⟨_,ok167⟩
  | 168 => ⟨_,ExactUpper.ok113⟩
  | 169 => ⟨_,ExactUpper.ok114⟩
  | 170 => ⟨_,ExactBroad.ok116⟩
  | 171 => ⟨_,ExactUpper.ok115⟩
  | 172 => ⟨_,ok172⟩
  | 173 => ⟨_,ok173⟩
  | 174 => ⟨_,ExactPrime.ok51⟩
  | 175 => ⟨_,ExactPrime.ok52⟩
  | 176 => ⟨_,ExactWest.ok77⟩
  | 177 => ⟨_,ExactPrime.ok53⟩
  | 178 => ⟨_,ExactUpper.ok120⟩
  | 179 => ⟨_,ExactPrime.ok54⟩
  | _+180 => ⟨_,ExactPrime.ok0⟩

def records := (rowsBatch0 ++ (rowsBatch1 ++ (rowsBatch2 ++ (rowsBatch3 ++ []))))
theorem paid : Lite.All bank records := (Lite.append completed0 (Lite.append completed1 (Lite.append completed2 (Lite.append completed3 (show Lite.All bank [] from fun _ h => nomatch h)))))
def included := records.map Lite.key
theorem verified : Regrid.Verified included := Lite.verified (d := bank) valid paid
#print axioms verified

end
end Thomson18.Ordered.ExactSmall01
