import T18.OrderedBatchBridge
import T18.OrderedSmall02Batch02
import T18.OrderedBroad
import T18.OrderedCentralCatalog
import T18.OrderedEastCatalog
import T18.OrderedLateCatalog
import T18.OrderedNorthCatalog
import T18.OrderedPrimeCatalog
import T18.OrderedSmall01
import T18.OrderedUpperCatalog
import T18.OrderedWestCatalog

namespace Thomson18.Ordered.ExactSmall02
noncomputable section
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 30000

theorem code33 : Leaf.catalogCheck speed33 (Dynamic.columns col33) = true := by decide +kernel
theorem ok33 : Leaf.ValidTable speed33 (Dynamic.line 715541752 1088074046) (Leaf.readCols (Dynamic.columns col33)) :=
  Dynamic.table code33 rows33

theorem code39 : Leaf.catalogCheck speed39 (Dynamic.columns col39) = true := by decide +kernel
theorem ok39 : Leaf.ValidTable speed39 (Dynamic.line 827755490 886103353) (Leaf.readCols (Dynamic.columns col39)) :=
  Dynamic.table code39 rows39

theorem code42 : Leaf.catalogCheck speed42 (Dynamic.columns col42) = true := by decide +kernel
theorem ok42 : Leaf.ValidTable speed42 (Dynamic.line 999852821 1016713168) (Leaf.readCols (Dynamic.columns col42)) :=
  Dynamic.table code42 rows42

theorem code63 : Leaf.catalogCheck speed63 (Dynamic.columns col63) = true := by decide +kernel
theorem ok63 : Leaf.ValidTable speed63 (Dynamic.line 1158475676 1655918445) (Leaf.readCols (Dynamic.columns col63)) :=
  Dynamic.table code63 rows63

theorem code98 : Leaf.catalogCheck speed98 (Dynamic.columns col98) = true := by decide +kernel
theorem ok98 : Leaf.ValidTable speed98 (Dynamic.line 1395265918 1829417116) (Leaf.readCols (Dynamic.columns col98)) :=
  Dynamic.table code98 rows98

theorem code107 : Leaf.catalogCheck speed107 (Dynamic.columns col107) = true := by decide +kernel
theorem ok107 : Leaf.ValidTable speed107 (Dynamic.line 1514324652 1520913920) (Leaf.readCols (Dynamic.columns col107)) :=
  Dynamic.table code107 rows107

theorem code118 : Leaf.catalogCheck speed118 (Dynamic.columns col118) = true := by decide +kernel
theorem ok118 : Leaf.ValidTable speed118 (Dynamic.line 1584390840 1613162837) (Leaf.readCols (Dynamic.columns col118)) :=
  Dynamic.table code118 rows118

theorem code122 : Leaf.catalogCheck speed122 (Dynamic.columns col122) = true := by decide +kernel
theorem ok122 : Leaf.ValidTable speed122 (Dynamic.line 1624330922 1666868605) (Leaf.readCols (Dynamic.columns col122)) :=
  Dynamic.table code122 rows122

theorem code130 : Leaf.catalogCheck speed130 (Dynamic.columns col130) = true := by decide +kernel
theorem ok130 : Leaf.ValidTable speed130 (Dynamic.line 1728196731 1753471969) (Leaf.readCols (Dynamic.columns col130)) :=
  Dynamic.table code130 rows130

theorem code138 : Leaf.catalogCheck speed138 (Dynamic.columns col138) = true := by decide +kernel
theorem ok138 : Leaf.ValidTable speed138 (Dynamic.line 1770092908 1800341330) (Leaf.readCols (Dynamic.columns col138)) :=
  Dynamic.table code138 rows138

theorem code143 : Leaf.catalogCheck speed143 (Dynamic.columns col143) = true := by decide +kernel
theorem ok143 : Leaf.ValidTable speed143 (Dynamic.line 1779658792 1802549699) (Leaf.readCols (Dynamic.columns col143)) :=
  Dynamic.table code143 rows143

theorem code150 : Leaf.catalogCheck speed150 (Dynamic.columns col150) = true := by decide +kernel
theorem ok150 : Leaf.ValidTable speed150 (Dynamic.line 1805321416 1833353599) (Leaf.readCols (Dynamic.columns col150)) :=
  Dynamic.table code150 rows150

theorem code171 : Leaf.catalogCheck speed171 (Dynamic.columns col171) = true := by decide +kernel
theorem ok171 : Leaf.ValidTable speed171 (Dynamic.line 1856474292 1858627666) (Leaf.readCols (Dynamic.columns col171)) :=
  Dynamic.table code171 rows171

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
  | 18 => ⟨_,ExactCentral.ok8⟩
  | 19 => ⟨_,ExactCentral.ok9⟩
  | 20 => ⟨_,ExactPrime.ok7⟩
  | 21 => ⟨_,ExactUpper.ok14⟩
  | 22 => ⟨_,ExactPrime.ok8⟩
  | 23 => ⟨_,ExactWest.ok10⟩
  | 24 => ⟨_,ExactWest.ok11⟩
  | 25 => ⟨_,ExactUpper.ok16⟩
  | 26 => ⟨_,ExactUpper.ok17⟩
  | 27 => ⟨_,ExactPrime.ok9⟩
  | 28 => ⟨_,ExactPrime.ok10⟩
  | 29 => ⟨_,ExactUpper.ok20⟩
  | 30 => ⟨_,ExactPrime.ok11⟩
  | 31 => ⟨_,ExactPrime.ok12⟩
  | 32 => ⟨_,ExactBroad.ok20⟩
  | 33 => ⟨_,ok33⟩
  | 34 => ⟨_,ExactUpper.ok23⟩
  | 35 => ⟨_,ExactPrime.ok13⟩
  | 36 => ⟨_,ExactWest.ok17⟩
  | 37 => ⟨_,ExactPrime.ok14⟩
  | 38 => ⟨_,ExactPrime.ok15⟩
  | 39 => ⟨_,ok39⟩
  | 40 => ⟨_,ExactNorth.ok17⟩
  | 41 => ⟨_,ExactPrime.ok16⟩
  | 42 => ⟨_,ok42⟩
  | 43 => ⟨_,ExactEast.ok19⟩
  | 44 => ⟨_,ExactPrime.ok17⟩
  | 45 => ⟨_,ExactNorth.ok21⟩
  | 46 => ⟨_,ExactUpper.ok33⟩
  | 47 => ⟨_,ExactPrime.ok18⟩
  | 48 => ⟨_,ExactWest.ok24⟩
  | 49 => ⟨_,ExactEast.ok23⟩
  | 50 => ⟨_,ExactNorth.ok24⟩
  | 51 => ⟨_,ExactPrime.ok19⟩
  | 52 => ⟨_,ExactWest.ok27⟩
  | 53 => ⟨_,ExactUpper.ok37⟩
  | 54 => ⟨_,ExactPrime.ok20⟩
  | 55 => ⟨_,ExactUpper.ok39⟩
  | 56 => ⟨_,ExactUpper.ok40⟩
  | 57 => ⟨_,ExactBroad.ok37⟩
  | 58 => ⟨_,ExactPrime.ok21⟩
  | 59 => ⟨_,ExactUpper.ok42⟩
  | 60 => ⟨_,ExactPrime.ok22⟩
  | 61 => ⟨_,ExactBroad.ok41⟩
  | 62 => ⟨_,ExactUpper.ok44⟩
  | 63 => ⟨_,ok63⟩
  | 64 => ⟨_,ExactPrime.ok23⟩
  | 65 => ⟨_,ExactUpper.ok46⟩
  | 66 => ⟨_,ExactBroad.ok45⟩
  | 67 => ⟨_,ExactUpper.ok47⟩
  | 68 => ⟨_,ExactWest.ok32⟩
  | 69 => ⟨_,ExactBroad.ok48⟩
  | 70 => ⟨_,ExactPrime.ok24⟩
  | 71 => ⟨_,ExactWest.ok34⟩
  | 72 => ⟨_,ExactPrime.ok25⟩
  | 73 => ⟨_,ExactUpper.ok50⟩
  | 74 => ⟨_,ExactPrime.ok26⟩
  | 75 => ⟨_,ExactBroad.ok53⟩
  | 76 => ⟨_,ExactBroad.ok54⟩
  | 77 => ⟨_,ExactUpper.ok52⟩
  | 78 => ⟨_,ExactPrime.ok27⟩
  | 79 => ⟨_,ExactWest.ok38⟩
  | 80 => ⟨_,ExactPrime.ok28⟩
  | 81 => ⟨_,ExactBroad.ok56⟩
  | 82 => ⟨_,ExactBroad.ok57⟩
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
  | 98 => ⟨_,ok98⟩
  | 99 => ⟨_,ExactUpper.ok66⟩
  | 100 => ⟨_,ExactUpper.ok68⟩
  | 101 => ⟨_,ExactPrime.ok33⟩
  | 102 => ⟨_,ExactBroad.ok75⟩
  | 103 => ⟨_,ExactWest.ok46⟩
  | 104 => ⟨_,ExactPrime.ok34⟩
  | 105 => ⟨_,ExactBroad.ok77⟩
  | 106 => ⟨_,ExactUpper.ok71⟩
  | 107 => ⟨_,ok107⟩
  | 108 => ⟨_,ExactNorth.ok43⟩
  | 109 => ⟨_,ExactPrime.ok35⟩
  | 110 => ⟨_,ExactBroad.ok81⟩
  | 111 => ⟨_,ExactPrime.ok36⟩
  | 112 => ⟨_,ExactPrime.ok37⟩
  | 113 => ⟨_,ExactUpper.ok76⟩
  | 114 => ⟨_,ExactUpper.ok77⟩
  | 115 => ⟨_,ExactUpper.ok78⟩
  | 116 => ⟨_,ExactUpper.ok79⟩
  | 117 => ⟨_,ExactPrime.ok38⟩
  | 118 => ⟨_,ok118⟩
  | 119 => ⟨_,ExactNorth.ok48⟩
  | 120 => ⟨_,ExactUpper.ok83⟩
  | 121 => ⟨_,ExactUpper.ok84⟩
  | 122 => ⟨_,ok122⟩
  | 123 => ⟨_,ExactNorth.ok49⟩
  | 124 => ⟨_,ExactPrime.ok39⟩
  | 125 => ⟨_,ExactPrime.ok40⟩
  | 126 => ⟨_,ExactPrime.ok41⟩
  | 127 => ⟨_,ExactSmall01.ok130⟩
  | 128 => ⟨_,ExactPrime.ok42⟩
  | 129 => ⟨_,ExactUpper.ok90⟩
  | 130 => ⟨_,ok130⟩
  | 131 => ⟨_,ExactUpper.ok92⟩
  | 132 => ⟨_,ExactBroad.ok97⟩
  | 133 => ⟨_,ExactUpper.ok93⟩
  | 134 => ⟨_,ExactLate.ok59⟩
  | 135 => ⟨_,ExactCentral.ok86⟩
  | 136 => ⟨_,ExactBroad.ok99⟩
  | 137 => ⟨_,ExactUpper.ok94⟩
  | 138 => ⟨_,ok138⟩
  | 139 => ⟨_,ExactUpper.ok96⟩
  | 140 => ⟨_,ExactUpper.ok97⟩
  | 141 => ⟨_,ExactSmall01.ok139⟩
  | 142 => ⟨_,ExactUpper.ok98⟩
  | 143 => ⟨_,ok143⟩
  | 144 => ⟨_,ExactUpper.ok99⟩
  | 145 => ⟨_,ExactNorth.ok54⟩
  | 146 => ⟨_,ExactBroad.ok103⟩
  | 147 => ⟨_,ExactUpper.ok102⟩
  | 148 => ⟨_,ExactNorth.ok55⟩
  | 149 => ⟨_,ExactNorth.ok56⟩
  | 150 => ⟨_,ok150⟩
  | 151 => ⟨_,ExactBroad.ok105⟩
  | 152 => ⟨_,ExactNorth.ok58⟩
  | 153 => ⟨_,ExactLate.ok65⟩
  | 154 => ⟨_,ExactPrime.ok44⟩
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
  | 167 => ⟨_,ExactSmall01.ok167⟩
  | 168 => ⟨_,ExactUpper.ok113⟩
  | 169 => ⟨_,ExactUpper.ok114⟩
  | 170 => ⟨_,ExactBroad.ok116⟩
  | 171 => ⟨_,ok171⟩
  | 172 => ⟨_,ExactUpper.ok115⟩
  | 173 => ⟨_,ExactSmall01.ok172⟩
  | 174 => ⟨_,ExactPrime.ok51⟩
  | 175 => ⟨_,ExactPrime.ok52⟩
  | 176 => ⟨_,ExactWest.ok77⟩
  | 177 => ⟨_,ExactPrime.ok53⟩
  | 178 => ⟨_,ExactUpper.ok120⟩
  | 179 => ⟨_,ExactPrime.ok54⟩
  | _+180 => ⟨_,ExactPrime.ok0⟩

def records := (rowsBatch0 ++ (rowsBatch1 ++ (rowsBatch2 ++ [])))
theorem paid : Lite.All bank records := (Lite.append completed0 (Lite.append completed1 (Lite.append completed2 (show Lite.All bank [] from fun _ h => nomatch h))))
def included := records.map Lite.key
theorem verified : Regrid.Verified included := Lite.verified (d := bank) valid paid
#print axioms verified

end
end Thomson18.Ordered.ExactSmall02
