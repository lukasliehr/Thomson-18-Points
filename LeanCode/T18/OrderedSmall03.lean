import T18.OrderedBatchBridge
import T18.OrderedSmall03Batch01
import T18.OrderedBroad
import T18.OrderedCentralCatalog
import T18.OrderedEastCatalog
import T18.OrderedNorthCatalog
import T18.OrderedPrimeCatalog
import T18.OrderedSmall01
import T18.OrderedSmall02
import T18.OrderedUpperCatalog
import T18.OrderedWestCatalog

namespace Thomson18.Ordered.ExactSmall03
noncomputable section
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 30000

theorem code0 : Leaf.catalogCheck speed0 (Dynamic.columns col0) = true := by decide +kernel
theorem ok0 : Leaf.ValidTable speed0 (Dynamic.line 715541752 755077793) (Leaf.readCols (Dynamic.columns col0)) :=
  Dynamic.table code0 rows0

theorem code43 : Leaf.catalogCheck speed43 (Dynamic.columns col43) = true := by decide +kernel
theorem ok43 : Leaf.ValidTable speed43 (Dynamic.line 989800820 999852822) (Leaf.readCols (Dynamic.columns col43)) :=
  Dynamic.table code43 rows43

theorem code44 : Leaf.catalogCheck speed44 (Dynamic.columns col44) = true := by decide +kernel
theorem ok44 : Leaf.ValidTable speed44 (Dynamic.line 999852821 1014744138) (Leaf.readCols (Dynamic.columns col44)) :=
  Dynamic.table code44 rows44

theorem code45 : Leaf.catalogCheck speed45 (Dynamic.columns col45) = true := by decide +kernel
theorem ok45 : Leaf.ValidTable speed45 (Dynamic.line 1050668895 1069535006) (Leaf.readCols (Dynamic.columns col45)) :=
  Dynamic.table code45 rows45

theorem code46 : Leaf.catalogCheck speed46 (Dynamic.columns col46) = true := by decide +kernel
theorem ok46 : Leaf.ValidTable speed46 (Dynamic.line 1069535005 1088074046) (Leaf.readCols (Dynamic.columns col46)) :=
  Dynamic.table code46 rows46

theorem code67 : Leaf.catalogCheck speed67 (Dynamic.columns col67) = true := by decide +kernel
theorem ok67 : Leaf.ValidTable speed67 (Dynamic.line 1158475676 1209159169) (Leaf.readCols (Dynamic.columns col67)) :=
  Dynamic.table code67 rows67

theorem code94 : Leaf.catalogCheck speed94 (Dynamic.columns col94) = true := by decide +kernel
theorem ok94 : Leaf.ValidTable speed94 (Dynamic.line 1326649916 1342517264) (Leaf.readCols (Dynamic.columns col94)) :=
  Dynamic.table code94 rows94

theorem code121 : Leaf.catalogCheck speed121 (Dynamic.columns col121) = true := by decide +kernel
theorem ok121 : Leaf.ValidTable speed121 (Dynamic.line 1565980311 1583128023) (Leaf.readCols (Dynamic.columns col121)) :=
  Dynamic.table code121 rows121

theorem code125 : Leaf.catalogCheck speed125 (Dynamic.columns col125) = true := by decide +kernel
theorem ok125 : Leaf.ValidTable speed125 (Dynamic.line 1605132687 1624330923) (Leaf.readCols (Dynamic.columns col125)) :=
  Dynamic.table code125 rows125

theorem code143 : Leaf.catalogCheck speed143 (Dynamic.columns col143) = true := by decide +kernel
theorem ok143 : Leaf.ValidTable speed143 (Dynamic.line 1798674207 1825713259) (Leaf.readCols (Dynamic.columns col143)) :=
  Dynamic.table code143 rows143

theorem code159 : Leaf.catalogCheck speed159 (Dynamic.columns col159) = true := by decide +kernel
theorem ok159 : Leaf.ValidTable speed159 (Dynamic.line 1829889832 1869357323) (Leaf.readCols (Dynamic.columns col159)) :=
  Dynamic.table code159 rows159

theorem code161 : Leaf.catalogCheck speed161 (Dynamic.columns col161) = true := by decide +kernel
theorem ok161 : Leaf.ValidTable speed161 (Dynamic.line 1830624324 1852345923) (Leaf.readCols (Dynamic.columns col161)) :=
  Dynamic.table code161 rows161

theorem code165 : Leaf.catalogCheck speed165 (Dynamic.columns col165) = true := by decide +kernel
theorem ok165 : Leaf.ValidTable speed165 (Dynamic.line 1844784243 1849656429) (Leaf.readCols (Dynamic.columns col165)) :=
  Dynamic.table code165 rows165

theorem valid : ∀ k, ∃ B, Leaf.ValidTable (words k) (Dynamic.line (leftEnds k) (rightEnds k)) B
  | 0 => ⟨_,ok0⟩
  | 1 => ⟨_,ExactPrime.ok0⟩
  | 2 => ⟨_,ExactBroad.ok0⟩
  | 3 => ⟨_,ExactPrime.ok1⟩
  | 4 => ⟨_,ExactPrime.ok2⟩
  | 5 => ⟨_,ExactUpper.ok3⟩
  | 6 => ⟨_,ExactWest.ok3⟩
  | 7 => ⟨_,ExactPrime.ok3⟩
  | 8 => ⟨_,ExactBroad.ok4⟩
  | 9 => ⟨_,ExactPrime.ok4⟩
  | 10 => ⟨_,ExactBroad.ok5⟩
  | 11 => ⟨_,ExactUpper.ok6⟩
  | 12 => ⟨_,ExactUpper.ok7⟩
  | 13 => ⟨_,ExactUpper.ok8⟩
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
  | 33 => ⟨_,ExactSmall02.ok33⟩
  | 34 => ⟨_,ExactUpper.ok23⟩
  | 35 => ⟨_,ExactPrime.ok13⟩
  | 36 => ⟨_,ExactWest.ok17⟩
  | 37 => ⟨_,ExactCentral.ok22⟩
  | 38 => ⟨_,ExactPrime.ok14⟩
  | 39 => ⟨_,ExactPrime.ok15⟩
  | 40 => ⟨_,ExactNorth.ok17⟩
  | 41 => ⟨_,ExactNorth.ok19⟩
  | 42 => ⟨_,ExactPrime.ok16⟩
  | 43 => ⟨_,ok43⟩
  | 44 => ⟨_,ok44⟩
  | 45 => ⟨_,ok45⟩
  | 46 => ⟨_,ok46⟩
  | 47 => ⟨_,ExactPrime.ok17⟩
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
  | 65 => ⟨_,ExactCentral.ok40⟩
  | 66 => ⟨_,ExactUpper.ok44⟩
  | 67 => ⟨_,ok67⟩
  | 68 => ⟨_,ExactSmall02.ok63⟩
  | 69 => ⟨_,ExactPrime.ok23⟩
  | 70 => ⟨_,ExactUpper.ok46⟩
  | 71 => ⟨_,ExactUpper.ok47⟩
  | 72 => ⟨_,ExactWest.ok32⟩
  | 73 => ⟨_,ExactBroad.ok48⟩
  | 74 => ⟨_,ExactPrime.ok24⟩
  | 75 => ⟨_,ExactWest.ok34⟩
  | 76 => ⟨_,ExactPrime.ok25⟩
  | 77 => ⟨_,ExactUpper.ok50⟩
  | 78 => ⟨_,ExactPrime.ok26⟩
  | 79 => ⟨_,ExactCentral.ok48⟩
  | 80 => ⟨_,ExactBroad.ok54⟩
  | 81 => ⟨_,ExactUpper.ok52⟩
  | 82 => ⟨_,ExactPrime.ok27⟩
  | 83 => ⟨_,ExactWest.ok38⟩
  | 84 => ⟨_,ExactPrime.ok28⟩
  | 85 => ⟨_,ExactBroad.ok56⟩
  | 86 => ⟨_,ExactUpper.ok55⟩
  | 87 => ⟨_,ExactUpper.ok56⟩
  | 88 => ⟨_,ExactNorth.ok35⟩
  | 89 => ⟨_,ExactUpper.ok58⟩
  | 90 => ⟨_,ExactBroad.ok61⟩
  | 91 => ⟨_,ExactBroad.ok63⟩
  | 92 => ⟨_,ExactUpper.ok59⟩
  | 93 => ⟨_,ExactPrime.ok29⟩
  | 94 => ⟨_,ok94⟩
  | 95 => ⟨_,ExactWest.ok41⟩
  | 96 => ⟨_,ExactPrime.ok31⟩
  | 97 => ⟨_,ExactWest.ok43⟩
  | 98 => ⟨_,ExactPrime.ok32⟩
  | 99 => ⟨_,ExactNorth.ok39⟩
  | 100 => ⟨_,ExactUpper.ok64⟩
  | 101 => ⟨_,ExactUpper.ok65⟩
  | 102 => ⟨_,ExactSmall02.ok98⟩
  | 103 => ⟨_,ExactUpper.ok66⟩
  | 104 => ⟨_,ExactUpper.ok68⟩
  | 105 => ⟨_,ExactPrime.ok33⟩
  | 106 => ⟨_,ExactBroad.ok75⟩
  | 107 => ⟨_,ExactWest.ok46⟩
  | 108 => ⟨_,ExactPrime.ok34⟩
  | 109 => ⟨_,ExactCentral.ok65⟩
  | 110 => ⟨_,ExactUpper.ok71⟩
  | 111 => ⟨_,ExactNorth.ok43⟩
  | 112 => ⟨_,ExactPrime.ok35⟩
  | 113 => ⟨_,ExactWest.ok49⟩
  | 114 => ⟨_,ExactBroad.ok81⟩
  | 115 => ⟨_,ExactPrime.ok36⟩
  | 116 => ⟨_,ExactPrime.ok37⟩
  | 117 => ⟨_,ExactUpper.ok76⟩
  | 118 => ⟨_,ExactUpper.ok77⟩
  | 119 => ⟨_,ExactUpper.ok78⟩
  | 120 => ⟨_,ExactUpper.ok79⟩
  | 121 => ⟨_,ok121⟩
  | 122 => ⟨_,ExactPrime.ok38⟩
  | 123 => ⟨_,ExactNorth.ok48⟩
  | 124 => ⟨_,ExactUpper.ok83⟩
  | 125 => ⟨_,ok125⟩
  | 126 => ⟨_,ExactUpper.ok84⟩
  | 127 => ⟨_,ExactNorth.ok49⟩
  | 128 => ⟨_,ExactCentral.ok77⟩
  | 129 => ⟨_,ExactPrime.ok39⟩
  | 130 => ⟨_,ExactPrime.ok40⟩
  | 131 => ⟨_,ExactPrime.ok41⟩
  | 132 => ⟨_,ExactWest.ok56⟩
  | 133 => ⟨_,ExactPrime.ok42⟩
  | 134 => ⟨_,ExactUpper.ok92⟩
  | 135 => ⟨_,ExactBroad.ok97⟩
  | 136 => ⟨_,ExactUpper.ok93⟩
  | 137 => ⟨_,ExactCentral.ok86⟩
  | 138 => ⟨_,ExactUpper.ok96⟩
  | 139 => ⟨_,ExactUpper.ok97⟩
  | 140 => ⟨_,ExactUpper.ok98⟩
  | 141 => ⟨_,ExactUpper.ok99⟩
  | 142 => ⟨_,ExactBroad.ok103⟩
  | 143 => ⟨_,ok143⟩
  | 144 => ⟨_,ExactUpper.ok102⟩
  | 145 => ⟨_,ExactNorth.ok55⟩
  | 146 => ⟨_,ExactSmall01.ok147⟩
  | 147 => ⟨_,ExactNorth.ok56⟩
  | 148 => ⟨_,ExactBroad.ok105⟩
  | 149 => ⟨_,ExactPrime.ok43⟩
  | 150 => ⟨_,ExactNorth.ok58⟩
  | 151 => ⟨_,ExactPrime.ok44⟩
  | 152 => ⟨_,ExactNorth.ok59⟩
  | 153 => ⟨_,ExactWest.ok65⟩
  | 154 => ⟨_,ExactCentral.ok97⟩
  | 155 => ⟨_,ExactPrime.ok45⟩
  | 156 => ⟨_,ExactPrime.ok46⟩
  | 157 => ⟨_,ExactBroad.ok109⟩
  | 158 => ⟨_,ExactPrime.ok47⟩
  | 159 => ⟨_,ok159⟩
  | 160 => ⟨_,ExactNorth.ok62⟩
  | 161 => ⟨_,ok161⟩
  | 162 => ⟨_,ExactBroad.ok110⟩
  | 163 => ⟨_,ExactWest.ok70⟩
  | 164 => ⟨_,ExactPrime.ok48⟩
  | 165 => ⟨_,ok165⟩
  | 166 => ⟨_,ExactPrime.ok49⟩
  | 167 => ⟨_,ExactWest.ok73⟩
  | 168 => ⟨_,ExactPrime.ok50⟩
  | 169 => ⟨_,ExactUpper.ok113⟩
  | 170 => ⟨_,ExactUpper.ok114⟩
  | 171 => ⟨_,ExactBroad.ok116⟩
  | 172 => ⟨_,ExactUpper.ok115⟩
  | 173 => ⟨_,ExactPrime.ok51⟩
  | 174 => ⟨_,ExactPrime.ok52⟩
  | 175 => ⟨_,ExactWest.ok77⟩
  | 176 => ⟨_,ExactPrime.ok53⟩
  | 177 => ⟨_,ExactUpper.ok120⟩
  | 178 => ⟨_,ExactPrime.ok54⟩
  | 179 => ⟨_,ExactCentral.ok113⟩
  | _+180 => ⟨_,ok0⟩

def records := (rowsBatch0 ++ (rowsBatch1 ++ []))
theorem paid : Lite.All bank records := (Lite.append completed0 (Lite.append completed1 (show Lite.All bank [] from fun _ h => nomatch h)))
def included := records.map Lite.key
theorem verified : Regrid.Verified included := Lite.verified (d := bank) valid paid
#print axioms verified

end
end Thomson18.Ordered.ExactSmall03
