import T18.OrderedBatchBridge
import T18.OrderedSmall04Batch01
import T18.OrderedBroad
import T18.OrderedCentralCatalog
import T18.OrderedEastCatalog
import T18.OrderedMiddle
import T18.OrderedNorthCatalog
import T18.OrderedPrimeCatalog
import T18.OrderedSmall01
import T18.OrderedSmall02
import T18.OrderedUpperCatalog
import T18.OrderedWestCatalog

namespace Thomson18.Ordered.ExactSmall04
noncomputable section
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 30000

theorem code0 : Leaf.catalogCheck speed0 (Dynamic.columns col0) = true := by decide +kernel
theorem ok0 : Leaf.ValidTable speed0 (Dynamic.line 715541752 728108833) (Leaf.readCols (Dynamic.columns col0)) :=
  Dynamic.table code0 rows0

theorem code39 : Leaf.catalogCheck speed39 (Dynamic.columns col39) = true := by decide +kernel
theorem ok39 : Leaf.ValidTable speed39 (Dynamic.line 853919874 1122497217) (Leaf.readCols (Dynamic.columns col39)) :=
  Dynamic.table code39 rows39

theorem code41 : Leaf.catalogCheck speed41 (Dynamic.columns col41) = true := by decide +kernel
theorem ok41 : Leaf.ValidTable speed41 (Dynamic.line 981786701 996947907) (Leaf.readCols (Dynamic.columns col41)) :=
  Dynamic.table code41 rows41

theorem code76 : Leaf.catalogCheck speed76 (Dynamic.columns col76) = true := by decide +kernel
theorem ok76 : Leaf.ValidTable speed76 (Dynamic.line 1284781671 1294088075) (Leaf.readCols (Dynamic.columns col76)) :=
  Dynamic.table code76 rows76

theorem code99 : Leaf.catalogCheck speed99 (Dynamic.columns col99) = true := by decide +kernel
theorem ok99 : Leaf.ValidTable speed99 (Dynamic.line 1395982444 1430652643) (Leaf.readCols (Dynamic.columns col99)) :=
  Dynamic.table code99 rows99

theorem code102 : Leaf.catalogCheck speed102 (Dynamic.columns col102) = true := by decide +kernel
theorem ok102 : Leaf.ValidTable speed102 (Dynamic.line 1412362200 1430652643) (Leaf.readCols (Dynamic.columns col102)) :=
  Dynamic.table code102 rows102

theorem code114 : Leaf.catalogCheck speed114 (Dynamic.columns col114) = true := by decide +kernel
theorem ok114 : Leaf.ValidTable speed114 (Dynamic.line 1514324652 1527474764) (Leaf.readCols (Dynamic.columns col114)) :=
  Dynamic.table code114 rows114

theorem code126 : Leaf.catalogCheck speed126 (Dynamic.columns col126) = true := by decide +kernel
theorem ok126 : Leaf.ValidTable speed126 (Dynamic.line 1594457379 1858063509) (Leaf.readCols (Dynamic.columns col126)) :=
  Dynamic.table code126 rows126

theorem code145 : Leaf.catalogCheck speed145 (Dynamic.columns col145) = true := by decide +kernel
theorem ok145 : Leaf.ValidTable speed145 (Dynamic.line 1788079669 1985252857) (Leaf.readCols (Dynamic.columns col145)) :=
  Dynamic.table code145 rows145

theorem code146 : Leaf.catalogCheck speed146 (Dynamic.columns col146) = true := by decide +kernel
theorem ok146 : Leaf.ValidTable speed146 (Dynamic.line 1788079669 1995301708) (Leaf.readCols (Dynamic.columns col146)) :=
  Dynamic.table code146 rows146

theorem code147 : Leaf.catalogCheck speed147 (Dynamic.columns col147) = true := by decide +kernel
theorem ok147 : Leaf.ValidTable speed147 (Dynamic.line 1789744511 1802549699) (Leaf.readCols (Dynamic.columns col147)) :=
  Dynamic.table code147 rows147

theorem code149 : Leaf.catalogCheck speed149 (Dynamic.columns col149) = true := by decide +kernel
theorem ok149 : Leaf.ValidTable speed149 (Dynamic.line 1792343939 1829889833) (Leaf.readCols (Dynamic.columns col149)) :=
  Dynamic.table code149 rows149

theorem code159 : Leaf.catalogCheck speed159 (Dynamic.columns col159) = true := by decide +kernel
theorem ok159 : Leaf.ValidTable speed159 (Dynamic.line 1823521018 1844784244) (Leaf.readCols (Dynamic.columns col159)) :=
  Dynamic.table code159 rows159

theorem code164 : Leaf.catalogCheck speed164 (Dynamic.columns col164) = true := by decide +kernel
theorem ok164 : Leaf.ValidTable speed164 (Dynamic.line 1828437971 1994789567) (Leaf.readCols (Dynamic.columns col164)) :=
  Dynamic.table code164 rows164

theorem code165 : Leaf.catalogCheck speed165 (Dynamic.columns col165) = true := by decide +kernel
theorem ok165 : Leaf.ValidTable speed165 (Dynamic.line 1829889832 1844585807) (Leaf.readCols (Dynamic.columns col165)) :=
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
  | 14 => ⟨_,ExactNorth.ok5⟩
  | 15 => ⟨_,ExactBroad.ok9⟩
  | 16 => ⟨_,ExactPrime.ok5⟩
  | 17 => ⟨_,ExactPrime.ok6⟩
  | 18 => ⟨_,ExactUpper.ok12⟩
  | 19 => ⟨_,ExactCentral.ok8⟩
  | 20 => ⟨_,ExactCentral.ok9⟩
  | 21 => ⟨_,ExactPrime.ok7⟩
  | 22 => ⟨_,ExactPrime.ok8⟩
  | 23 => ⟨_,ExactWest.ok10⟩
  | 24 => ⟨_,ExactUpper.ok16⟩
  | 25 => ⟨_,ExactUpper.ok17⟩
  | 26 => ⟨_,ExactPrime.ok9⟩
  | 27 => ⟨_,ExactPrime.ok10⟩
  | 28 => ⟨_,ExactUpper.ok20⟩
  | 29 => ⟨_,ExactPrime.ok11⟩
  | 30 => ⟨_,ExactPrime.ok12⟩
  | 31 => ⟨_,ExactBroad.ok20⟩
  | 32 => ⟨_,ExactSmall02.ok33⟩
  | 33 => ⟨_,ExactUpper.ok23⟩
  | 34 => ⟨_,ExactPrime.ok13⟩
  | 35 => ⟨_,ExactCentral.ok22⟩
  | 36 => ⟨_,ExactPrime.ok14⟩
  | 37 => ⟨_,ExactPrime.ok15⟩
  | 38 => ⟨_,ExactNorth.ok17⟩
  | 39 => ⟨_,ok39⟩
  | 40 => ⟨_,ExactPrime.ok16⟩
  | 41 => ⟨_,ok41⟩
  | 42 => ⟨_,ExactPrime.ok17⟩
  | 43 => ⟨_,ExactNorth.ok21⟩
  | 44 => ⟨_,ExactUpper.ok33⟩
  | 45 => ⟨_,ExactPrime.ok18⟩
  | 46 => ⟨_,ExactWest.ok24⟩
  | 47 => ⟨_,ExactEast.ok23⟩
  | 48 => ⟨_,ExactNorth.ok24⟩
  | 49 => ⟨_,ExactBroad.ok32⟩
  | 50 => ⟨_,ExactPrime.ok19⟩
  | 51 => ⟨_,ExactWest.ok27⟩
  | 52 => ⟨_,ExactUpper.ok37⟩
  | 53 => ⟨_,ExactPrime.ok20⟩
  | 54 => ⟨_,ExactUpper.ok39⟩
  | 55 => ⟨_,ExactUpper.ok40⟩
  | 56 => ⟨_,ExactBroad.ok37⟩
  | 57 => ⟨_,ExactPrime.ok21⟩
  | 58 => ⟨_,ExactUpper.ok42⟩
  | 59 => ⟨_,ExactPrime.ok22⟩
  | 60 => ⟨_,ExactCentral.ok40⟩
  | 61 => ⟨_,ExactBroad.ok41⟩
  | 62 => ⟨_,ExactUpper.ok44⟩
  | 63 => ⟨_,ExactSmall02.ok63⟩
  | 64 => ⟨_,ExactPrime.ok23⟩
  | 65 => ⟨_,ExactUpper.ok46⟩
  | 66 => ⟨_,ExactUpper.ok47⟩
  | 67 => ⟨_,ExactWest.ok32⟩
  | 68 => ⟨_,ExactBroad.ok48⟩
  | 69 => ⟨_,ExactPrime.ok24⟩
  | 70 => ⟨_,ExactWest.ok34⟩
  | 71 => ⟨_,ExactPrime.ok25⟩
  | 72 => ⟨_,ExactUpper.ok50⟩
  | 73 => ⟨_,ExactPrime.ok26⟩
  | 74 => ⟨_,ExactBroad.ok53⟩
  | 75 => ⟨_,ExactCentral.ok48⟩
  | 76 => ⟨_,ok76⟩
  | 77 => ⟨_,ExactBroad.ok54⟩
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
  | 98 => ⟨_,ExactSmall02.ok98⟩
  | 99 => ⟨_,ok99⟩
  | 100 => ⟨_,ExactUpper.ok66⟩
  | 101 => ⟨_,ExactBroad.ok70⟩
  | 102 => ⟨_,ok102⟩
  | 103 => ⟨_,ExactUpper.ok68⟩
  | 104 => ⟨_,ExactBroad.ok72⟩
  | 105 => ⟨_,ExactSmall01.ok100⟩
  | 106 => ⟨_,ExactPrime.ok33⟩
  | 107 => ⟨_,ExactBroad.ok75⟩
  | 108 => ⟨_,ExactWest.ok46⟩
  | 109 => ⟨_,ExactPrime.ok34⟩
  | 110 => ⟨_,ExactCentral.ok65⟩
  | 111 => ⟨_,ExactBroad.ok77⟩
  | 112 => ⟨_,ExactUpper.ok71⟩
  | 113 => ⟨_,ExactSmall01.ok108⟩
  | 114 => ⟨_,ok114⟩
  | 115 => ⟨_,ExactNorth.ok43⟩
  | 116 => ⟨_,ExactPrime.ok35⟩
  | 117 => ⟨_,ExactBroad.ok81⟩
  | 118 => ⟨_,ExactPrime.ok36⟩
  | 119 => ⟨_,ExactPrime.ok37⟩
  | 120 => ⟨_,ExactUpper.ok76⟩
  | 121 => ⟨_,ExactUpper.ok77⟩
  | 122 => ⟨_,ExactUpper.ok78⟩
  | 123 => ⟨_,ExactUpper.ok79⟩
  | 124 => ⟨_,ExactPrime.ok38⟩
  | 125 => ⟨_,ExactNorth.ok48⟩
  | 126 => ⟨_,ok126⟩
  | 127 => ⟨_,ExactUpper.ok83⟩
  | 128 => ⟨_,ExactUpper.ok84⟩
  | 129 => ⟨_,ExactNorth.ok49⟩
  | 130 => ⟨_,ExactPrime.ok39⟩
  | 131 => ⟨_,ExactPrime.ok40⟩
  | 132 => ⟨_,ExactPrime.ok41⟩
  | 133 => ⟨_,ExactPrime.ok42⟩
  | 134 => ⟨_,ExactBroad.ok93⟩
  | 135 => ⟨_,ExactUpper.ok92⟩
  | 136 => ⟨_,ExactBroad.ok97⟩
  | 137 => ⟨_,ExactUpper.ok93⟩
  | 138 => ⟨_,ExactCentral.ok86⟩
  | 139 => ⟨_,ExactBroad.ok99⟩
  | 140 => ⟨_,ExactUpper.ok96⟩
  | 141 => ⟨_,ExactUpper.ok97⟩
  | 142 => ⟨_,ExactUpper.ok98⟩
  | 143 => ⟨_,ExactUpper.ok99⟩
  | 144 => ⟨_,ExactNorth.ok54⟩
  | 145 => ⟨_,ok145⟩
  | 146 => ⟨_,ok146⟩
  | 147 => ⟨_,ok147⟩
  | 148 => ⟨_,ExactBroad.ok102⟩
  | 149 => ⟨_,ok149⟩
  | 150 => ⟨_,ExactBroad.ok103⟩
  | 151 => ⟨_,ExactUpper.ok102⟩
  | 152 => ⟨_,ExactNorth.ok55⟩
  | 153 => ⟨_,ExactMiddle.ok60⟩
  | 154 => ⟨_,ExactNorth.ok56⟩
  | 155 => ⟨_,ExactBroad.ok105⟩
  | 156 => ⟨_,ExactBroad.ok106⟩
  | 157 => ⟨_,ExactNorth.ok58⟩
  | 158 => ⟨_,ExactPrime.ok44⟩
  | 159 => ⟨_,ok159⟩
  | 160 => ⟨_,ExactPrime.ok45⟩
  | 161 => ⟨_,ExactPrime.ok46⟩
  | 162 => ⟨_,ExactBroad.ok109⟩
  | 163 => ⟨_,ExactPrime.ok47⟩
  | 164 => ⟨_,ok164⟩
  | 165 => ⟨_,ok165⟩
  | 166 => ⟨_,ExactNorth.ok62⟩
  | 167 => ⟨_,ExactBroad.ok110⟩
  | 168 => ⟨_,ExactPrime.ok48⟩
  | 169 => ⟨_,ExactBroad.ok111⟩
  | 170 => ⟨_,ExactPrime.ok49⟩
  | 171 => ⟨_,ExactPrime.ok50⟩
  | 172 => ⟨_,ExactUpper.ok114⟩
  | 173 => ⟨_,ExactBroad.ok116⟩
  | 174 => ⟨_,ExactUpper.ok115⟩
  | 175 => ⟨_,ExactPrime.ok51⟩
  | 176 => ⟨_,ExactPrime.ok52⟩
  | 177 => ⟨_,ExactPrime.ok53⟩
  | 178 => ⟨_,ExactUpper.ok120⟩
  | 179 => ⟨_,ExactPrime.ok54⟩
  | _+180 => ⟨_,ok0⟩

def records := (rowsBatch0 ++ (rowsBatch1 ++ []))
theorem paid : Lite.All bank records := (Lite.append completed0 (Lite.append completed1 (show Lite.All bank [] from fun _ h => nomatch h)))
def included := records.map Lite.key
theorem verified : Regrid.Verified included := Lite.verified (d := bank) valid paid
#print axioms verified

end
end Thomson18.Ordered.ExactSmall04
