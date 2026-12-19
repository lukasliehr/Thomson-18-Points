import T18.OrderedBatchBridge
import T18.OrderedSmall09Batch03
import T18.OrderedBroad
import T18.OrderedCentralCatalog
import T18.OrderedEastCatalog
import T18.OrderedNorthCatalog
import T18.OrderedPrimeCatalog
import T18.OrderedSmall03
import T18.OrderedSmall04
import T18.OrderedSmall05
import T18.OrderedSmall06
import T18.OrderedSmall07
import T18.OrderedSmall08
import T18.OrderedUpperCatalog
import T18.OrderedWestCatalog

namespace Thomson18.Ordered.ExactSmall09
noncomputable section
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 30000

theorem code6 : Leaf.catalogCheck speed6 (Dynamic.columns col6) = true := by decide +kernel
theorem ok6 : Leaf.ValidTable speed6 (Dynamic.line 715541752 1025527018) (Leaf.readCols (Dynamic.columns col6)) :=
  Dynamic.table code6 rows6

theorem code20 : Leaf.catalogCheck speed20 (Dynamic.columns col20) = true := by decide +kernel
theorem ok20 : Leaf.ValidTable speed20 (Dynamic.line 1016713167 1025527018) (Leaf.readCols (Dynamic.columns col20)) :=
  Dynamic.table code20 rows20

theorem code21 : Leaf.catalogCheck speed21 (Dynamic.columns col21) = true := by decide +kernel
theorem ok21 : Leaf.ValidTable speed21 (Dynamic.line 1038774401 1122497217) (Leaf.readCols (Dynamic.columns col21)) :=
  Dynamic.table code21 rows21

theorem code22 : Leaf.catalogCheck speed22 (Dynamic.columns col22) = true := by decide +kernel
theorem ok22 : Leaf.ValidTable speed22 (Dynamic.line 1043889679 1122497217) (Leaf.readCols (Dynamic.columns col22)) :=
  Dynamic.table code22 rows22

theorem code23 : Leaf.catalogCheck speed23 (Dynamic.columns col23) = true := by decide +kernel
theorem ok23 : Leaf.ValidTable speed23 (Dynamic.line 1069535005 1122497217) (Leaf.readCols (Dynamic.columns col23)) :=
  Dynamic.table code23 rows23

theorem code27 : Leaf.catalogCheck speed27 (Dynamic.columns col27) = true := by decide +kernel
theorem ok27 : Leaf.ValidTable speed27 (Dynamic.line 1140175425 1209159169) (Leaf.readCols (Dynamic.columns col27)) :=
  Dynamic.table code27 rows27

theorem code29 : Leaf.catalogCheck speed29 (Dynamic.columns col29) = true := by decide +kernel
theorem ok29 : Leaf.ValidTable speed29 (Dynamic.line 1140175425 1233215654) (Leaf.readCols (Dynamic.columns col29)) :=
  Dynamic.table code29 rows29

theorem code30 : Leaf.catalogCheck speed30 (Dynamic.columns col30) = true := by decide +kernel
theorem ok30 : Leaf.ValidTable speed30 (Dynamic.line 1140175425 1241799459) (Leaf.readCols (Dynamic.columns col30)) :=
  Dynamic.table code30 rows30

theorem code31 : Leaf.catalogCheck speed31 (Dynamic.columns col31) = true := by decide +kernel
theorem ok31 : Leaf.ValidTable speed31 (Dynamic.line 1140175425 1254058988) (Leaf.readCols (Dynamic.columns col31)) :=
  Dynamic.table code31 rows31

theorem code32 : Leaf.catalogCheck speed32 (Dynamic.columns col32) = true := by decide +kernel
theorem ok32 : Leaf.ValidTable speed32 (Dynamic.line 1140175425 1269181173) (Leaf.readCols (Dynamic.columns col32)) :=
  Dynamic.table code32 rows32

theorem code33 : Leaf.catalogCheck speed33 (Dynamic.columns col33) = true := by decide +kernel
theorem ok33 : Leaf.ValidTable speed33 (Dynamic.line 1140175425 1276974528) (Leaf.readCols (Dynamic.columns col33)) :=
  Dynamic.table code33 rows33

theorem code40 : Leaf.catalogCheck speed40 (Dynamic.columns col40) = true := by decide +kernel
theorem ok40 : Leaf.ValidTable speed40 (Dynamic.line 1140175425 1611320143) (Leaf.readCols (Dynamic.columns col40)) :=
  Dynamic.table code40 rows40

theorem code43 : Leaf.catalogCheck speed43 (Dynamic.columns col43) = true := by decide +kernel
theorem ok43 : Leaf.ValidTable speed43 (Dynamic.line 1140175425 1663484041) (Leaf.readCols (Dynamic.columns col43)) :=
  Dynamic.table code43 rows43

theorem code45 : Leaf.catalogCheck speed45 (Dynamic.columns col45) = true := by decide +kernel
theorem ok45 : Leaf.ValidTable speed45 (Dynamic.line 1140175425 1696245383) (Leaf.readCols (Dynamic.columns col45)) :=
  Dynamic.table code45 rows45

theorem code46 : Leaf.catalogCheck speed46 (Dynamic.columns col46) = true := by decide +kernel
theorem ok46 : Leaf.ValidTable speed46 (Dynamic.line 1140175425 1718739624) (Leaf.readCols (Dynamic.columns col46)) :=
  Dynamic.table code46 rows46

theorem code47 : Leaf.catalogCheck speed47 (Dynamic.columns col47) = true := by decide +kernel
theorem ok47 : Leaf.ValidTable speed47 (Dynamic.line 1140175425 1731665079) (Leaf.readCols (Dynamic.columns col47)) :=
  Dynamic.table code47 rows47

theorem code49 : Leaf.catalogCheck speed49 (Dynamic.columns col49) = true := by decide +kernel
theorem ok49 : Leaf.ValidTable speed49 (Dynamic.line 1140175425 1829417116) (Leaf.readCols (Dynamic.columns col49)) :=
  Dynamic.table code49 rows49

theorem code55 : Leaf.catalogCheck speed55 (Dynamic.columns col55) = true := by decide +kernel
theorem ok55 : Leaf.ValidTable speed55 (Dynamic.line 1147714423 1696245383) (Leaf.readCols (Dynamic.columns col55)) :=
  Dynamic.table code55 rows55

theorem code56 : Leaf.catalogCheck speed56 (Dynamic.columns col56) = true := by decide +kernel
theorem ok56 : Leaf.ValidTable speed56 (Dynamic.line 1147714423 1836305626) (Leaf.readCols (Dynamic.columns col56)) :=
  Dynamic.table code56 rows56

theorem code68 : Leaf.catalogCheck speed68 (Dynamic.columns col68) = true := by decide +kernel
theorem ok68 : Leaf.ValidTable speed68 (Dynamic.line 1241799458 1836305626) (Leaf.readCols (Dynamic.columns col68)) :=
  Dynamic.table code68 rows68

theorem code71 : Leaf.catalogCheck speed71 (Dynamic.columns col71) = true := by decide +kernel
theorem ok71 : Leaf.ValidTable speed71 (Dynamic.line 1276974527 1294088075) (Leaf.readCols (Dynamic.columns col71)) :=
  Dynamic.table code71 rows71

theorem code72 : Leaf.catalogCheck speed72 (Dynamic.columns col72) = true := by decide +kernel
theorem ok72 : Leaf.ValidTable speed72 (Dynamic.line 1276974527 1695483396) (Leaf.readCols (Dynamic.columns col72)) :=
  Dynamic.table code72 rows72

theorem code79 : Leaf.catalogCheck speed79 (Dynamic.columns col79) = true := by decide +kernel
theorem ok79 : Leaf.ValidTable speed79 (Dynamic.line 1294088074 1836305626) (Leaf.readCols (Dynamic.columns col79)) :=
  Dynamic.table code79 rows79

theorem code88 : Leaf.catalogCheck speed88 (Dynamic.columns col88) = true := by decide +kernel
theorem ok88 : Leaf.ValidTable speed88 (Dynamic.line 1344180362 1759778637) (Leaf.readCols (Dynamic.columns col88)) :=
  Dynamic.table code88 rows88

theorem code91 : Leaf.catalogCheck speed91 (Dynamic.columns col91) = true := by decide +kernel
theorem ok91 : Leaf.ValidTable speed91 (Dynamic.line 1387359716 1430652643) (Leaf.readCols (Dynamic.columns col91)) :=
  Dynamic.table code91 rows91

theorem code92 : Leaf.catalogCheck speed92 (Dynamic.columns col92) = true := by decide +kernel
theorem ok92 : Leaf.ValidTable speed92 (Dynamic.line 1387359716 1465184966) (Leaf.readCols (Dynamic.columns col92)) :=
  Dynamic.table code92 rows92

theorem code93 : Leaf.catalogCheck speed93 (Dynamic.columns col93) = true := by decide +kernel
theorem ok93 : Leaf.ValidTable speed93 (Dynamic.line 1387359716 1829417116) (Leaf.readCols (Dynamic.columns col93)) :=
  Dynamic.table code93 rows93

theorem code97 : Leaf.catalogCheck speed97 (Dynamic.columns col97) = true := by decide +kernel
theorem ok97 : Leaf.ValidTable speed97 (Dynamic.line 1458867484 1858063509) (Leaf.readCols (Dynamic.columns col97)) :=
  Dynamic.table code97 rows97

theorem code102 : Leaf.catalogCheck speed102 (Dynamic.columns col102) = true := by decide +kernel
theorem ok102 : Leaf.ValidTable speed102 (Dynamic.line 1474568615 1611320143) (Leaf.readCols (Dynamic.columns col102)) :=
  Dynamic.table code102 rows102

theorem code103 : Leaf.catalogCheck speed103 (Dynamic.columns col103) = true := by decide +kernel
theorem ok103 : Leaf.ValidTable speed103 (Dynamic.line 1480938605 1663484041) (Leaf.readCols (Dynamic.columns col103)) :=
  Dynamic.table code103 rows103

theorem code105 : Leaf.catalogCheck speed105 (Dynamic.columns col105) = true := by decide +kernel
theorem ok105 : Leaf.ValidTable speed105 (Dynamic.line 1536229149 1599466892) (Leaf.readCols (Dynamic.columns col105)) :=
  Dynamic.table code105 rows105

theorem code106 : Leaf.catalogCheck speed106 (Dynamic.columns col106) = true := by decide +kernel
theorem ok106 : Leaf.ValidTable speed106 (Dynamic.line 1536229149 1624330923) (Leaf.readCols (Dynamic.columns col106)) :=
  Dynamic.table code106 rows106

theorem code107 : Leaf.catalogCheck speed107 (Dynamic.columns col107) = true := by decide +kernel
theorem ok107 : Leaf.ValidTable speed107 (Dynamic.line 1536229149 1645081864) (Leaf.readCols (Dynamic.columns col107)) :=
  Dynamic.table code107 rows107

theorem code110 : Leaf.catalogCheck speed110 (Dynamic.columns col110) = true := by decide +kernel
theorem ok110 : Leaf.ValidTable speed110 (Dynamic.line 1536229149 1985252857) (Leaf.readCols (Dynamic.columns col110)) :=
  Dynamic.table code110 rows110

theorem code112 : Leaf.catalogCheck speed112 (Dynamic.columns col112) = true := by decide +kernel
theorem ok112 : Leaf.ValidTable speed112 (Dynamic.line 1536229149 1994789567) (Leaf.readCols (Dynamic.columns col112)) :=
  Dynamic.table code112 rows112

theorem code114 : Leaf.catalogCheck speed114 (Dynamic.columns col114) = true := by decide +kernel
theorem ok114 : Leaf.ValidTable speed114 (Dynamic.line 1561787166 1663484041) (Leaf.readCols (Dynamic.columns col114)) :=
  Dynamic.table code114 rows114

theorem code115 : Leaf.catalogCheck speed115 (Dynamic.columns col115) = true := by decide +kernel
theorem ok115 : Leaf.ValidTable speed115 (Dynamic.line 1586562054 1658064882) (Leaf.readCols (Dynamic.columns col115)) :=
  Dynamic.table code115 rows115

theorem code117 : Leaf.catalogCheck speed117 (Dynamic.columns col117) = true := by decide +kernel
theorem ok117 : Leaf.ValidTable speed117 (Dynamic.line 1599466891 1627972462) (Leaf.readCols (Dynamic.columns col117)) :=
  Dynamic.table code117 rows117

theorem code119 : Leaf.catalogCheck speed119 (Dynamic.columns col119) = true := by decide +kernel
theorem ok119 : Leaf.ValidTable speed119 (Dynamic.line 1617791209 1696245383) (Leaf.readCols (Dynamic.columns col119)) :=
  Dynamic.table code119 rows119

theorem code121 : Leaf.catalogCheck speed121 (Dynamic.columns col121) = true := by decide +kernel
theorem ok121 : Leaf.ValidTable speed121 (Dynamic.line 1651196822 1684770295) (Leaf.readCols (Dynamic.columns col121)) :=
  Dynamic.table code121 rows121

theorem code123 : Leaf.catalogCheck speed123 (Dynamic.columns col123) = true := by decide +kernel
theorem ok123 : Leaf.ValidTable speed123 (Dynamic.line 1655918444 1718739624) (Leaf.readCols (Dynamic.columns col123)) :=
  Dynamic.table code123 rows123

theorem code126 : Leaf.catalogCheck speed126 (Dynamic.columns col126) = true := by decide +kernel
theorem ok126 : Leaf.ValidTable speed126 (Dynamic.line 1676075446 2000000001) (Leaf.readCols (Dynamic.columns col126)) :=
  Dynamic.table code126 rows126

theorem code127 : Leaf.catalogCheck speed127 (Dynamic.columns col127) = true := by decide +kernel
theorem ok127 : Leaf.ValidTable speed127 (Dynamic.line 1679638477 1753050318) (Leaf.readCols (Dynamic.columns col127)) :=
  Dynamic.table code127 rows127

theorem code128 : Leaf.catalogCheck speed128 (Dynamic.columns col128) = true := by decide +kernel
theorem ok128 : Leaf.ValidTable speed128 (Dynamic.line 1679638477 1859888550) (Leaf.readCols (Dynamic.columns col128)) :=
  Dynamic.table code128 rows128

theorem code129 : Leaf.catalogCheck speed129 (Dynamic.columns col129) = true := by decide +kernel
theorem ok129 : Leaf.ValidTable speed129 (Dynamic.line 1679638477 1994789567) (Leaf.readCols (Dynamic.columns col129)) :=
  Dynamic.table code129 rows129

theorem code135 : Leaf.catalogCheck speed135 (Dynamic.columns col135) = true := by decide +kernel
theorem ok135 : Leaf.ValidTable speed135 (Dynamic.line 1691300327 2000000001) (Leaf.readCols (Dynamic.columns col135)) :=
  Dynamic.table code135 rows135

theorem code136 : Leaf.catalogCheck speed136 (Dynamic.columns col136) = true := by decide +kernel
theorem ok136 : Leaf.ValidTable speed136 (Dynamic.line 1695483395 1731665079) (Leaf.readCols (Dynamic.columns col136)) :=
  Dynamic.table code136 rows136

theorem code137 : Leaf.catalogCheck speed137 (Dynamic.columns col137) = true := by decide +kernel
theorem ok137 : Leaf.ValidTable speed137 (Dynamic.line 1708215443 2000000001) (Leaf.readCols (Dynamic.columns col137)) :=
  Dynamic.table code137 rows137

theorem code138 : Leaf.catalogCheck speed138 (Dynamic.columns col138) = true := by decide +kernel
theorem ok138 : Leaf.ValidTable speed138 (Dynamic.line 1731665078 1836305626) (Leaf.readCols (Dynamic.columns col138)) :=
  Dynamic.table code138 rows138

theorem code139 : Leaf.catalogCheck speed139 (Dynamic.columns col139) = true := by decide +kernel
theorem ok139 : Leaf.ValidTable speed139 (Dynamic.line 1734018698 1759778637) (Leaf.readCols (Dynamic.columns col139)) :=
  Dynamic.table code139 rows139

theorem code142 : Leaf.catalogCheck speed142 (Dynamic.columns col142) = true := by decide +kernel
theorem ok142 : Leaf.ValidTable speed142 (Dynamic.line 1759778636 1858063509) (Leaf.readCols (Dynamic.columns col142)) :=
  Dynamic.table code142 rows142

theorem code143 : Leaf.catalogCheck speed143 (Dynamic.columns col143) = true := by decide +kernel
theorem ok143 : Leaf.ValidTable speed143 (Dynamic.line 1767106093 1858063509) (Leaf.readCols (Dynamic.columns col143)) :=
  Dynamic.table code143 rows143

theorem code147 : Leaf.catalogCheck speed147 (Dynamic.columns col147) = true := by decide +kernel
theorem ok147 : Leaf.ValidTable speed147 (Dynamic.line 1788079669 1822423909) (Leaf.readCols (Dynamic.columns col147)) :=
  Dynamic.table code147 rows147

theorem code150 : Leaf.catalogCheck speed150 (Dynamic.columns col150) = true := by decide +kernel
theorem ok150 : Leaf.ValidTable speed150 (Dynamic.line 1790759852 1858063509) (Leaf.readCols (Dynamic.columns col150)) :=
  Dynamic.table code150 rows150

theorem code163 : Leaf.catalogCheck speed163 (Dynamic.columns col163) = true := by decide +kernel
theorem ok163 : Leaf.ValidTable speed163 (Dynamic.line 1910174595 2000000001) (Leaf.readCols (Dynamic.columns col163)) :=
  Dynamic.table code163 rows163

theorem okPage0 : ∀ k, ∃ B, Leaf.ValidTable (words0 k) (Dynamic.line (leftEnds0 k) (rightEnds0 k)) B
  | 0 => ⟨_,ExactSmall03.ok0⟩
  | 1 => ⟨_,ExactPrime.ok2⟩
  | 2 => ⟨_,ExactWest.ok3⟩
  | 3 => ⟨_,ExactPrime.ok3⟩
  | 4 => ⟨_,ExactNorth.ok5⟩
  | 5 => ⟨_,ExactBroad.ok9⟩
  | 6 => ⟨_,ok6⟩
  | 7 => ⟨_,ExactSmall05.ok17⟩
  | 8 => ⟨_,ExactCentral.ok8⟩
  | 9 => ⟨_,ExactSmall05.ok20⟩
  | 10 => ⟨_,ExactCentral.ok9⟩
  | 11 => ⟨_,ExactPrime.ok7⟩
  | 12 => ⟨_,ExactPrime.ok8⟩
  | 13 => ⟨_,ExactWest.ok10⟩
  | 14 => ⟨_,ExactPrime.ok10⟩
  | 15 => ⟨_,ExactPrime.ok11⟩
  | _+16 => ⟨_,ExactSmall03.ok0⟩

theorem okPage1 : ∀ k, ∃ B, Leaf.ValidTable (words1 k) (Dynamic.line (leftEnds1 k) (rightEnds1 k)) B
  | 0 => ⟨_,ExactPrime.ok13⟩
  | 1 => ⟨_,ExactCentral.ok22⟩
  | 2 => ⟨_,ExactPrime.ok15⟩
  | 3 => ⟨_,ExactPrime.ok16⟩
  | 4 => ⟨_,ok20⟩
  | 5 => ⟨_,ok21⟩
  | 6 => ⟨_,ok22⟩
  | 7 => ⟨_,ok23⟩
  | 8 => ⟨_,ExactSmall05.ok57⟩
  | 9 => ⟨_,ExactPrime.ok18⟩
  | 10 => ⟨_,ExactSmall07.ok20⟩
  | 11 => ⟨_,ok27⟩
  | 12 => ⟨_,ExactSmall07.ok22⟩
  | 13 => ⟨_,ok29⟩
  | 14 => ⟨_,ok30⟩
  | 15 => ⟨_,ok31⟩
  | _+16 => ⟨_,ExactPrime.ok13⟩

theorem okPage2 : ∀ k, ∃ B, Leaf.ValidTable (words2 k) (Dynamic.line (leftEnds2 k) (rightEnds2 k)) B
  | 0 => ⟨_,ok32⟩
  | 1 => ⟨_,ok33⟩
  | 2 => ⟨_,ExactEast.ok23⟩
  | 3 => ⟨_,ExactPrime.ok19⟩
  | 4 => ⟨_,ExactWest.ok27⟩
  | 5 => ⟨_,ExactPrime.ok20⟩
  | 6 => ⟨_,ExactPrime.ok21⟩
  | 7 => ⟨_,ExactSmall07.ok29⟩
  | 8 => ⟨_,ok40⟩
  | 9 => ⟨_,ExactUpper.ok42⟩
  | 10 => ⟨_,ExactSmall07.ok31⟩
  | 11 => ⟨_,ok43⟩
  | 12 => ⟨_,ExactSmall07.ok32⟩
  | 13 => ⟨_,ok45⟩
  | 14 => ⟨_,ok46⟩
  | 15 => ⟨_,ok47⟩
  | _+16 => ⟨_,ok32⟩

theorem okPage3 : ∀ k, ∃ B, Leaf.ValidTable (words3 k) (Dynamic.line (leftEnds3 k) (rightEnds3 k)) B
  | 0 => ⟨_,ExactSmall07.ok33⟩
  | 1 => ⟨_,ok49⟩
  | 2 => ⟨_,ExactSmall07.ok35⟩
  | 3 => ⟨_,ExactPrime.ok22⟩
  | 4 => ⟨_,ExactCentral.ok40⟩
  | 5 => ⟨_,ExactBroad.ok41⟩
  | 6 => ⟨_,ExactSmall07.ok38⟩
  | 7 => ⟨_,ok55⟩
  | 8 => ⟨_,ok56⟩
  | 9 => ⟨_,ExactPrime.ok23⟩
  | 10 => ⟨_,ExactSmall08.ok73⟩
  | 11 => ⟨_,ExactSmall07.ok39⟩
  | 12 => ⟨_,ExactSmall07.ok40⟩
  | 13 => ⟨_,ExactSmall07.ok41⟩
  | 14 => ⟨_,ExactWest.ok32⟩
  | 15 => ⟨_,ExactPrime.ok24⟩
  | _+16 => ⟨_,ExactSmall07.ok33⟩

theorem okPage4 : ∀ k, ∃ B, Leaf.ValidTable (words4 k) (Dynamic.line (leftEnds4 k) (rightEnds4 k)) B
  | 0 => ⟨_,ExactWest.ok34⟩
  | 1 => ⟨_,ExactPrime.ok25⟩
  | 2 => ⟨_,ExactUpper.ok50⟩
  | 3 => ⟨_,ExactSmall08.ok80⟩
  | 4 => ⟨_,ok68⟩
  | 5 => ⟨_,ExactPrime.ok26⟩
  | 6 => ⟨_,ExactBroad.ok53⟩
  | 7 => ⟨_,ok71⟩
  | 8 => ⟨_,ok72⟩
  | 9 => ⟨_,ExactCentral.ok48⟩
  | 10 => ⟨_,ExactPrime.ok27⟩
  | 11 => ⟨_,ExactWest.ok38⟩
  | 12 => ⟨_,ExactBroad.ok56⟩
  | 13 => ⟨_,ExactBroad.ok57⟩
  | 14 => ⟨_,ExactNorth.ok35⟩
  | 15 => ⟨_,ok79⟩
  | _+16 => ⟨_,ExactWest.ok34⟩

theorem okPage5 : ∀ k, ∃ B, Leaf.ValidTable (words5 k) (Dynamic.line (leftEnds5 k) (rightEnds5 k)) B
  | 0 => ⟨_,ExactSmall07.ok48⟩
  | 1 => ⟨_,ExactBroad.ok63⟩
  | 2 => ⟨_,ExactPrime.ok29⟩
  | 3 => ⟨_,ExactWest.ok41⟩
  | 4 => ⟨_,ExactSmall08.ok103⟩
  | 5 => ⟨_,ExactSmall05.ok111⟩
  | 6 => ⟨_,ExactPrime.ok31⟩
  | 7 => ⟨_,ExactWest.ok43⟩
  | 8 => ⟨_,ok88⟩
  | 9 => ⟨_,ExactNorth.ok39⟩
  | 10 => ⟨_,ExactSmall05.ok117⟩
  | 11 => ⟨_,ok91⟩
  | 12 => ⟨_,ok92⟩
  | 13 => ⟨_,ok93⟩
  | 14 => ⟨_,ExactUpper.ok65⟩
  | 15 => ⟨_,ExactPrime.ok33⟩
  | _+16 => ⟨_,ExactSmall07.ok48⟩

theorem okPage6 : ∀ k, ∃ B, Leaf.ValidTable (words6 k) (Dynamic.line (leftEnds6 k) (rightEnds6 k)) B
  | 0 => ⟨_,ExactWest.ok46⟩
  | 1 => ⟨_,ok97⟩
  | 2 => ⟨_,ExactPrime.ok34⟩
  | 3 => ⟨_,ExactCentral.ok65⟩
  | 4 => ⟨_,ExactBroad.ok77⟩
  | 5 => ⟨_,ExactUpper.ok71⟩
  | 6 => ⟨_,ok102⟩
  | 7 => ⟨_,ok103⟩
  | 8 => ⟨_,ExactNorth.ok43⟩
  | 9 => ⟨_,ok105⟩
  | 10 => ⟨_,ok106⟩
  | 11 => ⟨_,ok107⟩
  | 12 => ⟨_,ExactSmall05.ok140⟩
  | 13 => ⟨_,ExactUpper.ok77⟩
  | 14 => ⟨_,ok110⟩
  | 15 => ⟨_,ExactUpper.ok79⟩
  | _+16 => ⟨_,ExactWest.ok46⟩

theorem okPage7 : ∀ k, ∃ B, Leaf.ValidTable (words7 k) (Dynamic.line (leftEnds7 k) (rightEnds7 k)) B
  | 0 => ⟨_,ok112⟩
  | 1 => ⟨_,ExactSmall05.ok144⟩
  | 2 => ⟨_,ok114⟩
  | 3 => ⟨_,ok115⟩
  | 4 => ⟨_,ExactSmall04.ok126⟩
  | 5 => ⟨_,ok117⟩
  | 6 => ⟨_,ExactUpper.ok83⟩
  | 7 => ⟨_,ok119⟩
  | 8 => ⟨_,ExactNorth.ok49⟩
  | 9 => ⟨_,ok121⟩
  | 10 => ⟨_,ExactEast.ok49⟩
  | 11 => ⟨_,ok123⟩
  | 12 => ⟨_,ExactPrime.ok40⟩
  | 13 => ⟨_,ExactSmall08.ok147⟩
  | 14 => ⟨_,ok126⟩
  | 15 => ⟨_,ok127⟩
  | _+16 => ⟨_,ok112⟩

theorem okPage8 : ∀ k, ∃ B, Leaf.ValidTable (words8 k) (Dynamic.line (leftEnds8 k) (rightEnds8 k)) B
  | 0 => ⟨_,ok128⟩
  | 1 => ⟨_,ok129⟩
  | 2 => ⟨_,ExactSmall07.ok72⟩
  | 3 => ⟨_,ExactSmall07.ok73⟩
  | 4 => ⟨_,ExactSmall07.ok75⟩
  | 5 => ⟨_,ExactPrime.ok42⟩
  | 6 => ⟨_,ExactSmall08.ok149⟩
  | 7 => ⟨_,ok135⟩
  | 8 => ⟨_,ok136⟩
  | 9 => ⟨_,ok137⟩
  | 10 => ⟨_,ok138⟩
  | 11 => ⟨_,ok139⟩
  | 12 => ⟨_,ExactCentral.ok86⟩
  | 13 => ⟨_,ExactBroad.ok99⟩
  | 14 => ⟨_,ok142⟩
  | 15 => ⟨_,ok143⟩
  | _+16 => ⟨_,ok128⟩

theorem okPage9 : ∀ k, ∃ B, Leaf.ValidTable (words9 k) (Dynamic.line (leftEnds9 k) (rightEnds9 k)) B
  | 0 => ⟨_,ExactSmall05.ok167⟩
  | 1 => ⟨_,ExactSmall07.ok81⟩
  | 2 => ⟨_,ExactSmall07.ok82⟩
  | 3 => ⟨_,ok147⟩
  | 4 => ⟨_,ExactSmall04.ok145⟩
  | 5 => ⟨_,ExactSmall04.ok146⟩
  | 6 => ⟨_,ok150⟩
  | 7 => ⟨_,ExactSmall07.ok84⟩
  | 8 => ⟨_,ExactBroad.ok103⟩
  | 9 => ⟨_,ExactSmall06.ok179⟩
  | 10 => ⟨_,ExactNorth.ok56⟩
  | 11 => ⟨_,ExactSmall07.ok89⟩
  | 12 => ⟨_,ExactSmall04.ok164⟩
  | 13 => ⟨_,ExactSmall07.ok90⟩
  | 14 => ⟨_,ExactNorth.ok62⟩
  | 15 => ⟨_,ExactPrime.ok50⟩
  | _+16 => ⟨_,ExactSmall05.ok167⟩

theorem okPage10 : ∀ k, ∃ B, Leaf.ValidTable (words10 k) (Dynamic.line (leftEnds10 k) (rightEnds10 k)) B
  | 0 => ⟨_,ExactUpper.ok115⟩
  | 1 => ⟨_,ExactPrime.ok52⟩
  | 2 => ⟨_,ExactPrime.ok54⟩
  | 3 => ⟨_,ok163⟩
  | _+4 => ⟨_,ExactUpper.ok115⟩

theorem pageValid : ∀ j, Lite.Valid (bankPage j)
  | 0 => okPage0
  | 1 => okPage1
  | 2 => okPage2
  | 3 => okPage3
  | 4 => okPage4
  | 5 => okPage5
  | 6 => okPage6
  | 7 => okPage7
  | 8 => okPage8
  | 9 => okPage9
  | 10 => okPage10
  | _+11 => okPage0

theorem valid : Lite.Valid bank := fun i => pageValid (Nat.shiftRight i 4) (Nat.land i 15)

def records := (rowsBatch0 ++ (rowsBatch1 ++ (rowsBatch2 ++ (rowsBatch3 ++ []))))
theorem paid : Lite.All bank records := (Lite.append completed0 (Lite.append completed1 (Lite.append completed2 (Lite.append completed3 (show Lite.All bank [] from fun _ h => nomatch h)))))
def included := records.map Lite.key
theorem verified : Regrid.Verified included := Lite.verified (d := bank) valid paid
#print axioms verified

end
end Thomson18.Ordered.ExactSmall09
