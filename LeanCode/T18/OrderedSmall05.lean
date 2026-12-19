import T18.OrderedBatchBridge
import T18.OrderedSmall05Batch03
import T18.OrderedBroad
import T18.OrderedCentralCatalog
import T18.OrderedEastCatalog
import T18.OrderedNorthCatalog
import T18.OrderedPrimeCatalog
import T18.OrderedSmall01
import T18.OrderedSmall02
import T18.OrderedSmall03
import T18.OrderedSmall04
import T18.OrderedUpperCatalog
import T18.OrderedWestCatalog

namespace Thomson18.Ordered.ExactSmall05
noncomputable section
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 30000

theorem code17 : Leaf.catalogCheck speed17 (Dynamic.columns col17) = true := by decide +kernel
theorem ok17 : Leaf.ValidTable speed17 (Dynamic.line 715541752 1032426815) (Leaf.readCols (Dynamic.columns col17)) :=
  Dynamic.table code17 rows17

theorem code20 : Leaf.catalogCheck speed20 (Dynamic.columns col20) = true := by decide +kernel
theorem ok20 : Leaf.ValidTable speed20 (Dynamic.line 715541752 1035882358) (Leaf.readCols (Dynamic.columns col20)) :=
  Dynamic.table code20 rows20

theorem code43 : Leaf.catalogCheck speed43 (Dynamic.columns col43) = true := by decide +kernel
theorem ok43 : Leaf.ValidTable speed43 (Dynamic.line 989800820 1016713168) (Leaf.readCols (Dynamic.columns col43)) :=
  Dynamic.table code43 rows43

theorem code44 : Leaf.catalogCheck speed44 (Dynamic.columns col44) = true := by decide +kernel
theorem ok44 : Leaf.ValidTable speed44 (Dynamic.line 1014744137 1066632863) (Leaf.readCols (Dynamic.columns col44)) :=
  Dynamic.table code44 rows44

theorem code45 : Leaf.catalogCheck speed45 (Dynamic.columns col45) = true := by decide +kernel
theorem ok45 : Leaf.ValidTable speed45 (Dynamic.line 1016713167 1062876129) (Leaf.readCols (Dynamic.columns col45)) :=
  Dynamic.table code45 rows45

theorem code46 : Leaf.catalogCheck speed46 (Dynamic.columns col46) = true := by decide +kernel
theorem ok46 : Leaf.ValidTable speed46 (Dynamic.line 1050668895 1066726361) (Leaf.readCols (Dynamic.columns col46)) :=
  Dynamic.table code46 rows46

theorem code48 : Leaf.catalogCheck speed48 (Dynamic.columns col48) = true := by decide +kernel
theorem ok48 : Leaf.ValidTable speed48 (Dynamic.line 1061627174 1073802710) (Leaf.readCols (Dynamic.columns col48)) :=
  Dynamic.table code48 rows48

theorem code49 : Leaf.catalogCheck speed49 (Dynamic.columns col49) = true := by decide +kernel
theorem ok49 : Leaf.ValidTable speed49 (Dynamic.line 1061627174 1122497217) (Leaf.readCols (Dynamic.columns col49)) :=
  Dynamic.table code49 rows49

theorem code50 : Leaf.catalogCheck speed50 (Dynamic.columns col50) = true := by decide +kernel
theorem ok50 : Leaf.ValidTable speed50 (Dynamic.line 1069535005 1071403346) (Leaf.readCols (Dynamic.columns col50)) :=
  Dynamic.table code50 rows50

theorem code51 : Leaf.catalogCheck speed51 (Dynamic.columns col51) = true := by decide +kernel
theorem ok51 : Leaf.ValidTable speed51 (Dynamic.line 1073802709 1122497217) (Leaf.readCols (Dynamic.columns col51)) :=
  Dynamic.table code51 rows51

theorem code52 : Leaf.catalogCheck speed52 (Dynamic.columns col52) = true := by decide +kernel
theorem ok52 : Leaf.ValidTable speed52 (Dynamic.line 1087154601 1122497217) (Leaf.readCols (Dynamic.columns col52)) :=
  Dynamic.table code52 rows52

theorem code53 : Leaf.catalogCheck speed53 (Dynamic.columns col53) = true := by decide +kernel
theorem ok53 : Leaf.ValidTable speed53 (Dynamic.line 1088074045 1122497217) (Leaf.readCols (Dynamic.columns col53)) :=
  Dynamic.table code53 rows53

theorem code57 : Leaf.catalogCheck speed57 (Dynamic.columns col57) = true := by decide +kernel
theorem ok57 : Leaf.ValidTable speed57 (Dynamic.line 1122497216 1432603436) (Leaf.readCols (Dynamic.columns col57)) :=
  Dynamic.table code57 rows57

theorem code77 : Leaf.catalogCheck speed77 (Dynamic.columns col77) = true := by decide +kernel
theorem ok77 : Leaf.ValidTable speed77 (Dynamic.line 1209159168 1225587979) (Leaf.readCols (Dynamic.columns col77)) :=
  Dynamic.table code77 rows77

theorem code88 : Leaf.catalogCheck speed88 (Dynamic.columns col88) = true := by decide +kernel
theorem ok88 : Leaf.ValidTable speed88 (Dynamic.line 1262800041 1278539771) (Leaf.readCols (Dynamic.columns col88)) :=
  Dynamic.table code88 rows88

theorem code103 : Leaf.catalogCheck speed103 (Dynamic.columns col103) = true := by decide +kernel
theorem ok103 : Leaf.ValidTable speed103 (Dynamic.line 1296464750 1344180363) (Leaf.readCols (Dynamic.columns col103)) :=
  Dynamic.table code103 rows103

theorem code106 : Leaf.catalogCheck speed106 (Dynamic.columns col106) = true := by decide +kernel
theorem ok106 : Leaf.ValidTable speed106 (Dynamic.line 1309511683 1314085556) (Leaf.readCols (Dynamic.columns col106)) :=
  Dynamic.table code106 rows106

theorem code109 : Leaf.catalogCheck speed109 (Dynamic.columns col109) = true := by decide +kernel
theorem ok109 : Leaf.ValidTable speed109 (Dynamic.line 1322409537 1829417116) (Leaf.readCols (Dynamic.columns col109)) :=
  Dynamic.table code109 rows109

theorem code111 : Leaf.catalogCheck speed111 (Dynamic.columns col111) = true := by decide +kernel
theorem ok111 : Leaf.ValidTable speed111 (Dynamic.line 1344160326 1829417116) (Leaf.readCols (Dynamic.columns col111)) :=
  Dynamic.table code111 rows111

theorem code117 : Leaf.catalogCheck speed117 (Dynamic.columns col117) = true := by decide +kernel
theorem ok117 : Leaf.ValidTable speed117 (Dynamic.line 1344180362 1858063509) (Leaf.readCols (Dynamic.columns col117)) :=
  Dynamic.table code117 rows117

theorem code118 : Leaf.catalogCheck speed118 (Dynamic.columns col118) = true := by decide +kernel
theorem ok118 : Leaf.ValidTable speed118 (Dynamic.line 1391677758 1448712182) (Leaf.readCols (Dynamic.columns col118)) :=
  Dynamic.table code118 rows118

theorem code120 : Leaf.catalogCheck speed120 (Dynamic.columns col120) = true := by decide +kernel
theorem ok120 : Leaf.ValidTable speed120 (Dynamic.line 1395265918 1430652643) (Leaf.readCols (Dynamic.columns col120)) :=
  Dynamic.table code120 rows120

theorem code125 : Leaf.catalogCheck speed125 (Dynamic.columns col125) = true := by decide +kernel
theorem ok125 : Leaf.ValidTable speed125 (Dynamic.line 1424347915 1430652643) (Leaf.readCols (Dynamic.columns col125)) :=
  Dynamic.table code125 rows125

theorem code140 : Leaf.catalogCheck speed140 (Dynamic.columns col140) = true := by decide +kernel
theorem ok140 : Leaf.ValidTable speed140 (Dynamic.line 1536229149 1886999466) (Leaf.readCols (Dynamic.columns col140)) :=
  Dynamic.table code140 rows140

theorem code144 : Leaf.catalogCheck speed144 (Dynamic.columns col144) = true := by decide +kernel
theorem ok144 : Leaf.ValidTable speed144 (Dynamic.line 1536229149 2000000001) (Leaf.readCols (Dynamic.columns col144)) :=
  Dynamic.table code144 rows144

theorem code147 : Leaf.catalogCheck speed147 (Dynamic.columns col147) = true := by decide +kernel
theorem ok147 : Leaf.ValidTable speed147 (Dynamic.line 1594457379 1627972462) (Leaf.readCols (Dynamic.columns col147)) :=
  Dynamic.table code147 rows147

theorem code151 : Leaf.catalogCheck speed151 (Dynamic.columns col151) = true := by decide +kernel
theorem ok151 : Leaf.ValidTable speed151 (Dynamic.line 1624330922 1672857121) (Leaf.readCols (Dynamic.columns col151)) :=
  Dynamic.table code151 rows151

theorem code158 : Leaf.catalogCheck speed158 (Dynamic.columns col158) = true := by decide +kernel
theorem ok158 : Leaf.ValidTable speed158 (Dynamic.line 1713086087 1740305705) (Leaf.readCols (Dynamic.columns col158)) :=
  Dynamic.table code158 rows158

theorem code161 : Leaf.catalogCheck speed161 (Dynamic.columns col161) = true := by decide +kernel
theorem ok161 : Leaf.ValidTable speed161 (Dynamic.line 1735276754 1775721098) (Leaf.readCols (Dynamic.columns col161)) :=
  Dynamic.table code161 rows161

theorem code164 : Leaf.catalogCheck speed164 (Dynamic.columns col164) = true := by decide +kernel
theorem ok164 : Leaf.ValidTable speed164 (Dynamic.line 1745514493 1790759853) (Leaf.readCols (Dynamic.columns col164)) :=
  Dynamic.table code164 rows164

theorem code167 : Leaf.catalogCheck speed167 (Dynamic.columns col167) = true := by decide +kernel
theorem ok167 : Leaf.ValidTable speed167 (Dynamic.line 1767265940 1985252857) (Leaf.readCols (Dynamic.columns col167)) :=
  Dynamic.table code167 rows167

theorem code175 : Leaf.catalogCheck speed175 (Dynamic.columns col175) = true := by decide +kernel
theorem ok175 : Leaf.ValidTable speed175 (Dynamic.line 1790759852 1800783399) (Leaf.readCols (Dynamic.columns col175)) :=
  Dynamic.table code175 rows175

theorem code190 : Leaf.catalogCheck speed190 (Dynamic.columns col190) = true := by decide +kernel
theorem ok190 : Leaf.ValidTable speed190 (Dynamic.line 1829417115 1843574513) (Leaf.readCols (Dynamic.columns col190)) :=
  Dynamic.table code190 rows190

theorem code207 : Leaf.catalogCheck speed207 (Dynamic.columns col207) = true := by decide +kernel
theorem ok207 : Leaf.ValidTable speed207 (Dynamic.line 1894404123 1936173284) (Leaf.readCols (Dynamic.columns col207)) :=
  Dynamic.table code207 rows207

theorem code208 : Leaf.catalogCheck speed208 (Dynamic.columns col208) = true := by decide +kernel
theorem ok208 : Leaf.ValidTable speed208 (Dynamic.line 1907878402 1918332610) (Leaf.readCols (Dynamic.columns col208)) :=
  Dynamic.table code208 rows208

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
  | 17 => ⟨_,ok17⟩
  | 18 => ⟨_,ExactUpper.ok12⟩
  | 19 => ⟨_,ExactCentral.ok8⟩
  | 20 => ⟨_,ok20⟩
  | 21 => ⟨_,ExactCentral.ok9⟩
  | 22 => ⟨_,ExactPrime.ok7⟩
  | 23 => ⟨_,ExactUpper.ok14⟩
  | 24 => ⟨_,ExactPrime.ok8⟩
  | 25 => ⟨_,ExactWest.ok10⟩
  | 26 => ⟨_,ExactUpper.ok16⟩
  | 27 => ⟨_,ExactUpper.ok17⟩
  | 28 => ⟨_,ExactPrime.ok9⟩
  | 29 => ⟨_,ExactPrime.ok10⟩
  | 30 => ⟨_,ExactUpper.ok20⟩
  | 31 => ⟨_,ExactPrime.ok11⟩
  | 32 => ⟨_,ExactPrime.ok12⟩
  | 33 => ⟨_,ExactBroad.ok20⟩
  | 34 => ⟨_,ExactSmall02.ok33⟩
  | 35 => ⟨_,ExactUpper.ok23⟩
  | 36 => ⟨_,ExactPrime.ok13⟩
  | 37 => ⟨_,ExactCentral.ok22⟩
  | 38 => ⟨_,ExactPrime.ok14⟩
  | 39 => ⟨_,ExactPrime.ok15⟩
  | 40 => ⟨_,ExactNorth.ok17⟩
  | 41 => ⟨_,ExactSmall04.ok39⟩
  | 42 => ⟨_,ExactPrime.ok16⟩
  | 43 => ⟨_,ok43⟩
  | 44 => ⟨_,ok44⟩
  | 45 => ⟨_,ok45⟩
  | 46 => ⟨_,ok46⟩
  | 47 => ⟨_,ExactSmall03.ok45⟩
  | 48 => ⟨_,ok48⟩
  | 49 => ⟨_,ok49⟩
  | 50 => ⟨_,ok50⟩
  | 51 => ⟨_,ok51⟩
  | 52 => ⟨_,ok52⟩
  | 53 => ⟨_,ok53⟩
  | 54 => ⟨_,ExactPrime.ok17⟩
  | 55 => ⟨_,ExactNorth.ok21⟩
  | 56 => ⟨_,ExactUpper.ok33⟩
  | 57 => ⟨_,ok57⟩
  | 58 => ⟨_,ExactPrime.ok18⟩
  | 59 => ⟨_,ExactWest.ok24⟩
  | 60 => ⟨_,ExactEast.ok23⟩
  | 61 => ⟨_,ExactNorth.ok24⟩
  | 62 => ⟨_,ExactBroad.ok32⟩
  | 63 => ⟨_,ExactPrime.ok19⟩
  | 64 => ⟨_,ExactWest.ok27⟩
  | 65 => ⟨_,ExactUpper.ok37⟩
  | 66 => ⟨_,ExactPrime.ok20⟩
  | 67 => ⟨_,ExactUpper.ok39⟩
  | 68 => ⟨_,ExactUpper.ok40⟩
  | 69 => ⟨_,ExactBroad.ok37⟩
  | 70 => ⟨_,ExactPrime.ok21⟩
  | 71 => ⟨_,ExactUpper.ok42⟩
  | 72 => ⟨_,ExactPrime.ok22⟩
  | 73 => ⟨_,ExactCentral.ok40⟩
  | 74 => ⟨_,ExactBroad.ok41⟩
  | 75 => ⟨_,ExactUpper.ok44⟩
  | 76 => ⟨_,ExactSmall02.ok63⟩
  | 77 => ⟨_,ok77⟩
  | 78 => ⟨_,ExactPrime.ok23⟩
  | 79 => ⟨_,ExactUpper.ok46⟩
  | 80 => ⟨_,ExactUpper.ok47⟩
  | 81 => ⟨_,ExactWest.ok32⟩
  | 82 => ⟨_,ExactBroad.ok48⟩
  | 83 => ⟨_,ExactPrime.ok24⟩
  | 84 => ⟨_,ExactWest.ok34⟩
  | 85 => ⟨_,ExactPrime.ok25⟩
  | 86 => ⟨_,ExactUpper.ok50⟩
  | 87 => ⟨_,ExactPrime.ok26⟩
  | 88 => ⟨_,ok88⟩
  | 89 => ⟨_,ExactBroad.ok53⟩
  | 90 => ⟨_,ExactCentral.ok48⟩
  | 91 => ⟨_,ExactBroad.ok54⟩
  | 92 => ⟨_,ExactSmall01.ok77⟩
  | 93 => ⟨_,ExactUpper.ok52⟩
  | 94 => ⟨_,ExactPrime.ok27⟩
  | 95 => ⟨_,ExactWest.ok38⟩
  | 96 => ⟨_,ExactPrime.ok28⟩
  | 97 => ⟨_,ExactBroad.ok56⟩
  | 98 => ⟨_,ExactBroad.ok57⟩
  | 99 => ⟨_,ExactUpper.ok55⟩
  | 100 => ⟨_,ExactUpper.ok56⟩
  | 101 => ⟨_,ExactNorth.ok35⟩
  | 102 => ⟨_,ExactUpper.ok58⟩
  | 103 => ⟨_,ok103⟩
  | 104 => ⟨_,ExactBroad.ok61⟩
  | 105 => ⟨_,ExactBroad.ok63⟩
  | 106 => ⟨_,ok106⟩
  | 107 => ⟨_,ExactUpper.ok59⟩
  | 108 => ⟨_,ExactPrime.ok29⟩
  | 109 => ⟨_,ok109⟩
  | 110 => ⟨_,ExactWest.ok41⟩
  | 111 => ⟨_,ok111⟩
  | 112 => ⟨_,ExactPrime.ok31⟩
  | 113 => ⟨_,ExactWest.ok43⟩
  | 114 => ⟨_,ExactPrime.ok32⟩
  | 115 => ⟨_,ExactNorth.ok39⟩
  | 116 => ⟨_,ExactUpper.ok64⟩
  | 117 => ⟨_,ok117⟩
  | 118 => ⟨_,ok118⟩
  | 119 => ⟨_,ExactUpper.ok65⟩
  | 120 => ⟨_,ok120⟩
  | 121 => ⟨_,ExactSmall02.ok98⟩
  | 122 => ⟨_,ExactUpper.ok66⟩
  | 123 => ⟨_,ExactBroad.ok70⟩
  | 124 => ⟨_,ExactUpper.ok68⟩
  | 125 => ⟨_,ok125⟩
  | 126 => ⟨_,ExactBroad.ok72⟩
  | 127 => ⟨_,ExactPrime.ok33⟩
  | 128 => ⟨_,ExactBroad.ok75⟩
  | 129 => ⟨_,ExactWest.ok46⟩
  | 130 => ⟨_,ExactPrime.ok34⟩
  | 131 => ⟨_,ExactCentral.ok65⟩
  | 132 => ⟨_,ExactBroad.ok77⟩
  | 133 => ⟨_,ExactUpper.ok71⟩
  | 134 => ⟨_,ExactNorth.ok43⟩
  | 135 => ⟨_,ExactPrime.ok35⟩
  | 136 => ⟨_,ExactBroad.ok81⟩
  | 137 => ⟨_,ExactPrime.ok36⟩
  | 138 => ⟨_,ExactPrime.ok37⟩
  | 139 => ⟨_,ExactUpper.ok76⟩
  | 140 => ⟨_,ok140⟩
  | 141 => ⟨_,ExactUpper.ok77⟩
  | 142 => ⟨_,ExactUpper.ok78⟩
  | 143 => ⟨_,ExactUpper.ok79⟩
  | 144 => ⟨_,ok144⟩
  | 145 => ⟨_,ExactPrime.ok38⟩
  | 146 => ⟨_,ExactNorth.ok48⟩
  | 147 => ⟨_,ok147⟩
  | 148 => ⟨_,ExactSmall04.ok126⟩
  | 149 => ⟨_,ExactUpper.ok83⟩
  | 150 => ⟨_,ExactUpper.ok84⟩
  | 151 => ⟨_,ok151⟩
  | 152 => ⟨_,ExactNorth.ok49⟩
  | 153 => ⟨_,ExactPrime.ok39⟩
  | 154 => ⟨_,ExactPrime.ok40⟩
  | 155 => ⟨_,ExactPrime.ok41⟩
  | 156 => ⟨_,ExactPrime.ok42⟩
  | 157 => ⟨_,ExactSmall01.ok132⟩
  | 158 => ⟨_,ok158⟩
  | 159 => ⟨_,ExactBroad.ok93⟩
  | 160 => ⟨_,ExactUpper.ok92⟩
  | 161 => ⟨_,ok161⟩
  | 162 => ⟨_,ExactBroad.ok97⟩
  | 163 => ⟨_,ExactUpper.ok93⟩
  | 164 => ⟨_,ok164⟩
  | 165 => ⟨_,ExactCentral.ok86⟩
  | 166 => ⟨_,ExactBroad.ok99⟩
  | 167 => ⟨_,ok167⟩
  | 168 => ⟨_,ExactUpper.ok96⟩
  | 169 => ⟨_,ExactUpper.ok97⟩
  | 170 => ⟨_,ExactUpper.ok98⟩
  | 171 => ⟨_,ExactUpper.ok99⟩
  | 172 => ⟨_,ExactSmall04.ok145⟩
  | 173 => ⟨_,ExactSmall04.ok146⟩
  | 174 => ⟨_,ExactBroad.ok102⟩
  | 175 => ⟨_,ok175⟩
  | 176 => ⟨_,ExactBroad.ok103⟩
  | 177 => ⟨_,ExactUpper.ok102⟩
  | 178 => ⟨_,ExactNorth.ok55⟩
  | 179 => ⟨_,ExactNorth.ok56⟩
  | 180 => ⟨_,ExactBroad.ok105⟩
  | 181 => ⟨_,ExactBroad.ok106⟩
  | 182 => ⟨_,ExactNorth.ok58⟩
  | 183 => ⟨_,ExactPrime.ok44⟩
  | 184 => ⟨_,ExactPrime.ok45⟩
  | 185 => ⟨_,ExactPrime.ok46⟩
  | 186 => ⟨_,ExactBroad.ok109⟩
  | 187 => ⟨_,ExactWest.ok68⟩
  | 188 => ⟨_,ExactPrime.ok47⟩
  | 189 => ⟨_,ExactSmall04.ok164⟩
  | 190 => ⟨_,ok190⟩
  | 191 => ⟨_,ExactNorth.ok62⟩
  | 192 => ⟨_,ExactBroad.ok110⟩
  | 193 => ⟨_,ExactPrime.ok48⟩
  | 194 => ⟨_,ExactBroad.ok111⟩
  | 195 => ⟨_,ExactUpper.ok110⟩
  | 196 => ⟨_,ExactPrime.ok49⟩
  | 197 => ⟨_,ExactPrime.ok50⟩
  | 198 => ⟨_,ExactUpper.ok113⟩
  | 199 => ⟨_,ExactUpper.ok114⟩
  | 200 => ⟨_,ExactBroad.ok116⟩
  | 201 => ⟨_,ExactUpper.ok115⟩
  | 202 => ⟨_,ExactSmall01.ok173⟩
  | 203 => ⟨_,ExactPrime.ok51⟩
  | 204 => ⟨_,ExactPrime.ok52⟩
  | 205 => ⟨_,ExactPrime.ok53⟩
  | 206 => ⟨_,ExactUpper.ok120⟩
  | 207 => ⟨_,ok207⟩
  | 208 => ⟨_,ok208⟩
  | 209 => ⟨_,ExactPrime.ok54⟩
  | _+210 => ⟨_,ExactPrime.ok0⟩

def records := (rowsBatch0 ++ (rowsBatch1 ++ (rowsBatch2 ++ (rowsBatch3 ++ []))))
theorem paid : Lite.All bank records := (Lite.append completed0 (Lite.append completed1 (Lite.append completed2 (Lite.append completed3 (show Lite.All bank [] from fun _ h => nomatch h)))))
def included := records.map Lite.key
theorem verified : Regrid.Verified included := Lite.verified (d := bank) valid paid
#print axioms verified

end
end Thomson18.Ordered.ExactSmall05
