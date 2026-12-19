import T18.OrderedBatchBridge
import T18.OrderedBroadBatch03
import T18.OrderedCentralCatalog
import T18.OrderedNorthCatalog
import T18.OrderedPrimeCatalog
import T18.OrderedUpperCatalog

namespace Thomson18.Ordered.ExactBroad
noncomputable section
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 30000

theorem code0 : Leaf.catalogCheck speed0 (Dynamic.columns col0) = true := by decide +kernel
theorem ok0 : Leaf.ValidTable speed0 (Dynamic.line 715541752 968352036) (Leaf.readCols (Dynamic.columns col0)) :=
  Dynamic.table code0 rows0

theorem code4 : Leaf.catalogCheck speed4 (Dynamic.columns col4) = true := by decide +kernel
theorem ok4 : Leaf.ValidTable speed4 (Dynamic.line 715541752 996947907) (Leaf.readCols (Dynamic.columns col4)) :=
  Dynamic.table code4 rows4

theorem code5 : Leaf.catalogCheck speed5 (Dynamic.columns col5) = true := by decide +kernel
theorem ok5 : Leaf.ValidTable speed5 (Dynamic.line 715541752 1001524967) (Leaf.readCols (Dynamic.columns col5)) :=
  Dynamic.table code5 rows5

theorem code9 : Leaf.catalogCheck speed9 (Dynamic.columns col9) = true := by decide +kernel
theorem ok9 : Leaf.ValidTable speed9 (Dynamic.line 715541752 1022597509) (Leaf.readCols (Dynamic.columns col9)) :=
  Dynamic.table code9 rows9

theorem code20 : Leaf.catalogCheck speed20 (Dynamic.columns col20) = true := by decide +kernel
theorem ok20 : Leaf.ValidTable speed20 (Dynamic.line 715541752 1083578550) (Leaf.readCols (Dynamic.columns col20)) :=
  Dynamic.table code20 rows20

theorem code23 : Leaf.catalogCheck speed23 (Dynamic.columns col23) = true := by decide +kernel
theorem ok23 : Leaf.ValidTable speed23 (Dynamic.line 853919874 921509171) (Leaf.readCols (Dynamic.columns col23)) :=
  Dynamic.table code23 rows23

theorem code24 : Leaf.catalogCheck speed24 (Dynamic.columns col24) = true := by decide +kernel
theorem ok24 : Leaf.ValidTable speed24 (Dynamic.line 953784914 968352036) (Leaf.readCols (Dynamic.columns col24)) :=
  Dynamic.table code24 rows24

theorem code25 : Leaf.catalogCheck speed25 (Dynamic.columns col25) = true := by decide +kernel
theorem ok25 : Leaf.ValidTable speed25 (Dynamic.line 953784914 982703244) (Leaf.readCols (Dynamic.columns col25)) :=
  Dynamic.table code25 rows25

theorem code26 : Leaf.catalogCheck speed26 (Dynamic.columns col26) = true := by decide +kernel
theorem ok26 : Leaf.ValidTable speed26 (Dynamic.line 978624373 1022597509) (Leaf.readCols (Dynamic.columns col26)) :=
  Dynamic.table code26 rows26

theorem code27 : Leaf.catalogCheck speed27 (Dynamic.columns col27) = true := by decide +kernel
theorem ok27 : Leaf.ValidTable speed27 (Dynamic.line 1024648782 1071403346) (Leaf.readCols (Dynamic.columns col27)) :=
  Dynamic.table code27 rows27

theorem code28 : Leaf.catalogCheck speed28 (Dynamic.columns col28) = true := by decide +kernel
theorem ok28 : Leaf.ValidTable speed28 (Dynamic.line 1047922932 1083578550) (Leaf.readCols (Dynamic.columns col28)) :=
  Dynamic.table code28 rows28

theorem code29 : Leaf.catalogCheck speed29 (Dynamic.columns col29) = true := by decide +kernel
theorem ok29 : Leaf.ValidTable speed29 (Dynamic.line 1066726360 1122497217) (Leaf.readCols (Dynamic.columns col29)) :=
  Dynamic.table code29 rows29

theorem code32 : Leaf.catalogCheck speed32 (Dynamic.columns col32) = true := by decide +kernel
theorem ok32 : Leaf.ValidTable speed32 (Dynamic.line 1140175425 1474568616) (Leaf.readCols (Dynamic.columns col32)) :=
  Dynamic.table code32 rows32

theorem code37 : Leaf.catalogCheck speed37 (Dynamic.columns col37) = true := by decide +kernel
theorem ok37 : Leaf.ValidTable speed37 (Dynamic.line 1140175425 1586562055) (Leaf.readCols (Dynamic.columns col37)) :=
  Dynamic.table code37 rows37

theorem code41 : Leaf.catalogCheck speed41 (Dynamic.columns col41) = true := by decide +kernel
theorem ok41 : Leaf.ValidTable speed41 (Dynamic.line 1147714423 1617791210) (Leaf.readCols (Dynamic.columns col41)) :=
  Dynamic.table code41 rows41

theorem code45 : Leaf.catalogCheck speed45 (Dynamic.columns col45) = true := by decide +kernel
theorem ok45 : Leaf.ValidTable speed45 (Dynamic.line 1222564494 1290993395) (Leaf.readCols (Dynamic.columns col45)) :=
  Dynamic.table code45 rows45

theorem code47 : Leaf.catalogCheck speed47 (Dynamic.columns col47) = true := by decide +kernel
theorem ok47 : Leaf.ValidTable speed47 (Dynamic.line 1233215653 1309511684) (Leaf.readCols (Dynamic.columns col47)) :=
  Dynamic.table code47 rows47

theorem code48 : Leaf.catalogCheck speed48 (Dynamic.columns col48) = true := by decide +kernel
theorem ok48 : Leaf.ValidTable speed48 (Dynamic.line 1233215653 1734018699) (Leaf.readCols (Dynamic.columns col48)) :=
  Dynamic.table code48 rows48

theorem code53 : Leaf.catalogCheck speed53 (Dynamic.columns col53) = true := by decide +kernel
theorem ok53 : Leaf.ValidTable speed53 (Dynamic.line 1262800041 1695483396) (Leaf.readCols (Dynamic.columns col53)) :=
  Dynamic.table code53 rows53

theorem code54 : Leaf.catalogCheck speed54 (Dynamic.columns col54) = true := by decide +kernel
theorem ok54 : Leaf.ValidTable speed54 (Dynamic.line 1284781671 1695483396) (Leaf.readCols (Dynamic.columns col54)) :=
  Dynamic.table code54 rows54

theorem code56 : Leaf.catalogCheck speed56 (Dynamic.columns col56) = true := by decide +kernel
theorem ok56 : Leaf.ValidTable speed56 (Dynamic.line 1294088074 1728775273) (Leaf.readCols (Dynamic.columns col56)) :=
  Dynamic.table code56 rows56

theorem code57 : Leaf.catalogCheck speed57 (Dynamic.columns col57) = true := by decide +kernel
theorem ok57 : Leaf.ValidTable speed57 (Dynamic.line 1294088074 1731665079) (Leaf.readCols (Dynamic.columns col57)) :=
  Dynamic.table code57 rows57

theorem code61 : Leaf.catalogCheck speed61 (Dynamic.columns col61) = true := by decide +kernel
theorem ok61 : Leaf.ValidTable speed61 (Dynamic.line 1296464750 1734018699) (Leaf.readCols (Dynamic.columns col61)) :=
  Dynamic.table code61 rows61

theorem code62 : Leaf.catalogCheck speed62 (Dynamic.columns col62) = true := by decide +kernel
theorem ok62 : Leaf.ValidTable speed62 (Dynamic.line 1298776673 1344180363) (Leaf.readCols (Dynamic.columns col62)) :=
  Dynamic.table code62 rows62

theorem code63 : Leaf.catalogCheck speed63 (Dynamic.columns col63) = true := by decide +kernel
theorem ok63 : Leaf.ValidTable speed63 (Dynamic.line 1298776673 1734018699) (Leaf.readCols (Dynamic.columns col63)) :=
  Dynamic.table code63 rows63

theorem code70 : Leaf.catalogCheck speed70 (Dynamic.columns col70) = true := by decide +kernel
theorem ok70 : Leaf.ValidTable speed70 (Dynamic.line 1408107589 1829417116) (Leaf.readCols (Dynamic.columns col70)) :=
  Dynamic.table code70 rows70

theorem code72 : Leaf.catalogCheck speed72 (Dynamic.columns col72) = true := by decide +kernel
theorem ok72 : Leaf.ValidTable speed72 (Dynamic.line 1424347915 1829417116) (Leaf.readCols (Dynamic.columns col72)) :=
  Dynamic.table code72 rows72

theorem code74 : Leaf.catalogCheck speed74 (Dynamic.columns col74) = true := by decide +kernel
theorem ok74 : Leaf.ValidTable speed74 (Dynamic.line 1448712181 1465184966) (Leaf.readCols (Dynamic.columns col74)) :=
  Dynamic.table code74 rows74

theorem code75 : Leaf.catalogCheck speed75 (Dynamic.columns col75) = true := by decide +kernel
theorem ok75 : Leaf.ValidTable speed75 (Dynamic.line 1448712181 1829417116) (Leaf.readCols (Dynamic.columns col75)) :=
  Dynamic.table code75 rows75

theorem code77 : Leaf.catalogCheck speed77 (Dynamic.columns col77) = true := by decide +kernel
theorem ok77 : Leaf.ValidTable speed77 (Dynamic.line 1465184965 1858063509) (Leaf.readCols (Dynamic.columns col77)) :=
  Dynamic.table code77 rows77

theorem code79 : Leaf.catalogCheck speed79 (Dynamic.columns col79) = true := by decide +kernel
theorem ok79 : Leaf.ValidTable speed79 (Dynamic.line 1520913919 1586562055) (Leaf.readCols (Dynamic.columns col79)) :=
  Dynamic.table code79 rows79

theorem code81 : Leaf.catalogCheck speed81 (Dynamic.columns col81) = true := by decide +kernel
theorem ok81 : Leaf.ValidTable speed81 (Dynamic.line 1536229149 1843574513) (Leaf.readCols (Dynamic.columns col81)) :=
  Dynamic.table code81 rows81

theorem code92 : Leaf.catalogCheck speed92 (Dynamic.columns col92) = true := by decide +kernel
theorem ok92 : Leaf.ValidTable speed92 (Dynamic.line 1695483395 1728775273) (Leaf.readCols (Dynamic.columns col92)) :=
  Dynamic.table code92 rows92

theorem code93 : Leaf.catalogCheck speed93 (Dynamic.columns col93) = true := by decide +kernel
theorem ok93 : Leaf.ValidTable speed93 (Dynamic.line 1727202623 1985252857) (Leaf.readCols (Dynamic.columns col93)) :=
  Dynamic.table code93 rows93

theorem code94 : Leaf.catalogCheck speed94 (Dynamic.columns col94) = true := by decide +kernel
theorem ok94 : Leaf.ValidTable speed94 (Dynamic.line 1730672962 1773479322) (Leaf.readCols (Dynamic.columns col94)) :=
  Dynamic.table code94 rows94

theorem code96 : Leaf.catalogCheck speed96 (Dynamic.columns col96) = true := by decide +kernel
theorem ok96 : Leaf.ValidTable speed96 (Dynamic.line 1734550069 1793506048) (Leaf.readCols (Dynamic.columns col96)) :=
  Dynamic.table code96 rows96

theorem code97 : Leaf.catalogCheck speed97 (Dynamic.columns col97) = true := by decide +kernel
theorem ok97 : Leaf.ValidTable speed97 (Dynamic.line 1735276754 1994789567) (Leaf.readCols (Dynamic.columns col97)) :=
  Dynamic.table code97 rows97

theorem code99 : Leaf.catalogCheck speed99 (Dynamic.columns col99) = true := by decide +kernel
theorem ok99 : Leaf.ValidTable speed99 (Dynamic.line 1754203210 2000000001) (Leaf.readCols (Dynamic.columns col99)) :=
  Dynamic.table code99 rows99

theorem code102 : Leaf.catalogCheck speed102 (Dynamic.columns col102) = true := by decide +kernel
theorem ok102 : Leaf.ValidTable speed102 (Dynamic.line 1789744511 1994789567) (Leaf.readCols (Dynamic.columns col102)) :=
  Dynamic.table code102 rows102

theorem code103 : Leaf.catalogCheck speed103 (Dynamic.columns col103) = true := by decide +kernel
theorem ok103 : Leaf.ValidTable speed103 (Dynamic.line 1792343939 2000000001) (Leaf.readCols (Dynamic.columns col103)) :=
  Dynamic.table code103 rows103

theorem code105 : Leaf.catalogCheck speed105 (Dynamic.columns col105) = true := by decide +kernel
theorem ok105 : Leaf.ValidTable speed105 (Dynamic.line 1805321416 1994789567) (Leaf.readCols (Dynamic.columns col105)) :=
  Dynamic.table code105 rows105

theorem code106 : Leaf.catalogCheck speed106 (Dynamic.columns col106) = true := by decide +kernel
theorem ok106 : Leaf.ValidTable speed106 (Dynamic.line 1809004366 2000000001) (Leaf.readCols (Dynamic.columns col106)) :=
  Dynamic.table code106 rows106

theorem code108 : Leaf.catalogCheck speed108 (Dynamic.columns col108) = true := by decide +kernel
theorem ok108 : Leaf.ValidTable speed108 (Dynamic.line 1826608003 1856474293) (Leaf.readCols (Dynamic.columns col108)) :=
  Dynamic.table code108 rows108

theorem code109 : Leaf.catalogCheck speed109 (Dynamic.columns col109) = true := by decide +kernel
theorem ok109 : Leaf.ValidTable speed109 (Dynamic.line 1826608003 2000000001) (Leaf.readCols (Dynamic.columns col109)) :=
  Dynamic.table code109 rows109

theorem code110 : Leaf.catalogCheck speed110 (Dynamic.columns col110) = true := by decide +kernel
theorem ok110 : Leaf.ValidTable speed110 (Dynamic.line 1830624324 1994789567) (Leaf.readCols (Dynamic.columns col110)) :=
  Dynamic.table code110 rows110

theorem code111 : Leaf.catalogCheck speed111 (Dynamic.columns col111) = true := by decide +kernel
theorem ok111 : Leaf.ValidTable speed111 (Dynamic.line 1837389452 2000000001) (Leaf.readCols (Dynamic.columns col111)) :=
  Dynamic.table code111 rows111

theorem code113 : Leaf.catalogCheck speed113 (Dynamic.columns col113) = true := by decide +kernel
theorem ok113 : Leaf.ValidTable speed113 (Dynamic.line 1853779058 1877364323) (Leaf.readCols (Dynamic.columns col113)) :=
  Dynamic.table code113 rows113

theorem code115 : Leaf.catalogCheck speed115 (Dynamic.columns col115) = true := by decide +kernel
theorem ok115 : Leaf.ValidTable speed115 (Dynamic.line 1856340486 1888915033) (Leaf.readCols (Dynamic.columns col115)) :=
  Dynamic.table code115 rows115

theorem code116 : Leaf.catalogCheck speed116 (Dynamic.columns col116) = true := by decide +kernel
theorem ok116 : Leaf.ValidTable speed116 (Dynamic.line 1856340486 2000000001) (Leaf.readCols (Dynamic.columns col116)) :=
  Dynamic.table code116 rows116

theorem valid : ∀ k, ∃ B, Leaf.ValidTable (words k) (Dynamic.line (leftEnds k) (rightEnds k)) B
  | 0 => ⟨_,ok0⟩
  | 1 => ⟨_,ExactPrime.ok2⟩
  | 2 => ⟨_,ExactUpper.ok3⟩
  | 3 => ⟨_,ExactPrime.ok3⟩
  | 4 => ⟨_,ok4⟩
  | 5 => ⟨_,ok5⟩
  | 6 => ⟨_,ExactUpper.ok6⟩
  | 7 => ⟨_,ExactUpper.ok7⟩
  | 8 => ⟨_,ExactNorth.ok5⟩
  | 9 => ⟨_,ok9⟩
  | 10 => ⟨_,ExactPrime.ok6⟩
  | 11 => ⟨_,ExactUpper.ok12⟩
  | 12 => ⟨_,ExactCentral.ok8⟩
  | 13 => ⟨_,ExactCentral.ok9⟩
  | 14 => ⟨_,ExactPrime.ok7⟩
  | 15 => ⟨_,ExactPrime.ok8⟩
  | 16 => ⟨_,ExactUpper.ok17⟩
  | 17 => ⟨_,ExactPrime.ok10⟩
  | 18 => ⟨_,ExactUpper.ok20⟩
  | 19 => ⟨_,ExactPrime.ok11⟩
  | 20 => ⟨_,ok20⟩
  | 21 => ⟨_,ExactPrime.ok13⟩
  | 22 => ⟨_,ExactPrime.ok15⟩
  | 23 => ⟨_,ok23⟩
  | 24 => ⟨_,ok24⟩
  | 25 => ⟨_,ok25⟩
  | 26 => ⟨_,ok26⟩
  | 27 => ⟨_,ok27⟩
  | 28 => ⟨_,ok28⟩
  | 29 => ⟨_,ok29⟩
  | 30 => ⟨_,ExactUpper.ok33⟩
  | 31 => ⟨_,ExactPrime.ok18⟩
  | 32 => ⟨_,ok32⟩
  | 33 => ⟨_,ExactPrime.ok19⟩
  | 34 => ⟨_,ExactUpper.ok37⟩
  | 35 => ⟨_,ExactPrime.ok20⟩
  | 36 => ⟨_,ExactUpper.ok40⟩
  | 37 => ⟨_,ok37⟩
  | 38 => ⟨_,ExactPrime.ok21⟩
  | 39 => ⟨_,ExactUpper.ok42⟩
  | 40 => ⟨_,ExactPrime.ok22⟩
  | 41 => ⟨_,ok41⟩
  | 42 => ⟨_,ExactUpper.ok44⟩
  | 43 => ⟨_,ExactPrime.ok23⟩
  | 44 => ⟨_,ExactUpper.ok46⟩
  | 45 => ⟨_,ok45⟩
  | 46 => ⟨_,ExactUpper.ok47⟩
  | 47 => ⟨_,ok47⟩
  | 48 => ⟨_,ok48⟩
  | 49 => ⟨_,ExactPrime.ok24⟩
  | 50 => ⟨_,ExactPrime.ok25⟩
  | 51 => ⟨_,ExactUpper.ok50⟩
  | 52 => ⟨_,ExactPrime.ok26⟩
  | 53 => ⟨_,ok53⟩
  | 54 => ⟨_,ok54⟩
  | 55 => ⟨_,ExactPrime.ok27⟩
  | 56 => ⟨_,ok56⟩
  | 57 => ⟨_,ok57⟩
  | 58 => ⟨_,ExactUpper.ok56⟩
  | 59 => ⟨_,ExactNorth.ok35⟩
  | 60 => ⟨_,ExactUpper.ok58⟩
  | 61 => ⟨_,ok61⟩
  | 62 => ⟨_,ok62⟩
  | 63 => ⟨_,ok63⟩
  | 64 => ⟨_,ExactPrime.ok29⟩
  | 65 => ⟨_,ExactPrime.ok31⟩
  | 66 => ⟨_,ExactNorth.ok39⟩
  | 67 => ⟨_,ExactUpper.ok64⟩
  | 68 => ⟨_,ExactUpper.ok65⟩
  | 69 => ⟨_,ExactUpper.ok66⟩
  | 70 => ⟨_,ok70⟩
  | 71 => ⟨_,ExactUpper.ok68⟩
  | 72 => ⟨_,ok72⟩
  | 73 => ⟨_,ExactPrime.ok33⟩
  | 74 => ⟨_,ok74⟩
  | 75 => ⟨_,ok75⟩
  | 76 => ⟨_,ExactPrime.ok34⟩
  | 77 => ⟨_,ok77⟩
  | 78 => ⟨_,ExactUpper.ok71⟩
  | 79 => ⟨_,ok79⟩
  | 80 => ⟨_,ExactNorth.ok43⟩
  | 81 => ⟨_,ok81⟩
  | 82 => ⟨_,ExactUpper.ok76⟩
  | 83 => ⟨_,ExactUpper.ok77⟩
  | 84 => ⟨_,ExactUpper.ok78⟩
  | 85 => ⟨_,ExactUpper.ok79⟩
  | 86 => ⟨_,ExactUpper.ok81⟩
  | 87 => ⟨_,ExactUpper.ok83⟩
  | 88 => ⟨_,ExactUpper.ok84⟩
  | 89 => ⟨_,ExactNorth.ok49⟩
  | 90 => ⟨_,ExactPrime.ok40⟩
  | 91 => ⟨_,ExactPrime.ok42⟩
  | 92 => ⟨_,ok92⟩
  | 93 => ⟨_,ok93⟩
  | 94 => ⟨_,ok94⟩
  | 95 => ⟨_,ExactUpper.ok92⟩
  | 96 => ⟨_,ok96⟩
  | 97 => ⟨_,ok97⟩
  | 98 => ⟨_,ExactCentral.ok86⟩
  | 99 => ⟨_,ok99⟩
  | 100 => ⟨_,ExactUpper.ok96⟩
  | 101 => ⟨_,ExactUpper.ok98⟩
  | 102 => ⟨_,ok102⟩
  | 103 => ⟨_,ok103⟩
  | 104 => ⟨_,ExactUpper.ok102⟩
  | 105 => ⟨_,ok105⟩
  | 106 => ⟨_,ok106⟩
  | 107 => ⟨_,ExactPrime.ok45⟩
  | 108 => ⟨_,ok108⟩
  | 109 => ⟨_,ok109⟩
  | 110 => ⟨_,ok110⟩
  | 111 => ⟨_,ok111⟩
  | 112 => ⟨_,ExactPrime.ok50⟩
  | 113 => ⟨_,ok113⟩
  | 114 => ⟨_,ExactUpper.ok114⟩
  | 115 => ⟨_,ok115⟩
  | 116 => ⟨_,ok116⟩
  | 117 => ⟨_,ExactPrime.ok52⟩
  | _+118 => ⟨_,ok0⟩

def records := (rowsBatch0 ++ (rowsBatch1 ++ (rowsBatch2 ++ (rowsBatch3 ++ []))))
theorem paid : Lite.All bank records := (Lite.append completed0 (Lite.append completed1 (Lite.append completed2 (Lite.append completed3 (show Lite.All bank [] from fun _ h => nomatch h)))))
def included := records.map Lite.key
theorem verified : Regrid.Verified included := Lite.verified (d := bank) valid paid
#print axioms verified

end
end Thomson18.Ordered.ExactBroad
