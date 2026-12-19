import T18.OrderedBatchBridge
import T18.OrderedSmall07Batch03
import T18.OrderedBroad
import T18.OrderedPrimeCatalog
import T18.OrderedSmall05
import T18.OrderedSmall06
import T18.OrderedUpperCatalog

namespace Thomson18.Ordered.ExactSmall07
noncomputable section
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 30000

theorem code10 : Leaf.catalogCheck speed10 (Dynamic.columns col10) = true := by decide +kernel
theorem ok10 : Leaf.ValidTable speed10 (Dynamic.line 1004841113 1048808849) (Leaf.readCols (Dynamic.columns col10)) :=
  Dynamic.table code10 rows10

theorem code11 : Leaf.catalogCheck speed11 (Dynamic.columns col11) = true := by decide +kernel
theorem ok11 : Leaf.ValidTable speed11 (Dynamic.line 1022597508 1122497217) (Leaf.readCols (Dynamic.columns col11)) :=
  Dynamic.table code11 rows11

theorem code12 : Leaf.catalogCheck speed12 (Dynamic.columns col12) = true := by decide +kernel
theorem ok12 : Leaf.ValidTable speed12 (Dynamic.line 1032426814 1122497217) (Leaf.readCols (Dynamic.columns col12)) :=
  Dynamic.table code12 rows12

theorem code13 : Leaf.catalogCheck speed13 (Dynamic.columns col13) = true := by decide +kernel
theorem ok13 : Leaf.ValidTable speed13 (Dynamic.line 1066632862 1122497217) (Leaf.readCols (Dynamic.columns col13)) :=
  Dynamic.table code13 rows13

theorem code16 : Leaf.catalogCheck speed16 (Dynamic.columns col16) = true := by decide +kernel
theorem ok16 : Leaf.ValidTable speed16 (Dynamic.line 1083578549 1122497217) (Leaf.readCols (Dynamic.columns col16)) :=
  Dynamic.table code16 rows16

theorem code19 : Leaf.catalogCheck speed19 (Dynamic.columns col19) = true := by decide +kernel
theorem ok19 : Leaf.ValidTable speed19 (Dynamic.line 1122497216 1531397778) (Leaf.readCols (Dynamic.columns col19)) :=
  Dynamic.table code19 rows19

theorem code20 : Leaf.catalogCheck speed20 (Dynamic.columns col20) = true := by decide +kernel
theorem ok20 : Leaf.ValidTable speed20 (Dynamic.line 1122497216 1836305626) (Leaf.readCols (Dynamic.columns col20)) :=
  Dynamic.table code20 rows20

theorem code21 : Leaf.catalogCheck speed21 (Dynamic.columns col21) = true := by decide +kernel
theorem ok21 : Leaf.ValidTable speed21 (Dynamic.line 1140175425 1147714424) (Leaf.readCols (Dynamic.columns col21)) :=
  Dynamic.table code21 rows21

theorem code22 : Leaf.catalogCheck speed22 (Dynamic.columns col22) = true := by decide +kernel
theorem ok22 : Leaf.ValidTable speed22 (Dynamic.line 1140175425 1222564495) (Leaf.readCols (Dynamic.columns col22)) :=
  Dynamic.table code22 rows22

theorem code23 : Leaf.catalogCheck speed23 (Dynamic.columns col23) = true := by decide +kernel
theorem ok23 : Leaf.ValidTable speed23 (Dynamic.line 1140175425 1255669226) (Leaf.readCols (Dynamic.columns col23)) :=
  Dynamic.table code23 rows23

theorem code24 : Leaf.catalogCheck speed24 (Dynamic.columns col24) = true := by decide +kernel
theorem ok24 : Leaf.ValidTable speed24 (Dynamic.line 1140175425 1280884048) (Leaf.readCols (Dynamic.columns col24)) :=
  Dynamic.table code24 rows24

theorem code26 : Leaf.catalogCheck speed26 (Dynamic.columns col26) = true := by decide +kernel
theorem ok26 : Leaf.ValidTable speed26 (Dynamic.line 1140175425 1531397778) (Leaf.readCols (Dynamic.columns col26)) :=
  Dynamic.table code26 rows26

theorem code28 : Leaf.catalogCheck speed28 (Dynamic.columns col28) = true := by decide +kernel
theorem ok28 : Leaf.ValidTable speed28 (Dynamic.line 1140175425 1590989755) (Leaf.readCols (Dynamic.columns col28)) :=
  Dynamic.table code28 rows28

theorem code29 : Leaf.catalogCheck speed29 (Dynamic.columns col29) = true := by decide +kernel
theorem ok29 : Leaf.ValidTable speed29 (Dynamic.line 1140175425 1603855543) (Leaf.readCols (Dynamic.columns col29)) :=
  Dynamic.table code29 rows29

theorem code31 : Leaf.catalogCheck speed31 (Dynamic.columns col31) = true := by decide +kernel
theorem ok31 : Leaf.ValidTable speed31 (Dynamic.line 1140175425 1658064882) (Leaf.readCols (Dynamic.columns col31)) :=
  Dynamic.table code31 rows31

theorem code32 : Leaf.catalogCheck speed32 (Dynamic.columns col32) = true := by decide +kernel
theorem ok32 : Leaf.ValidTable speed32 (Dynamic.line 1140175425 1695483396) (Leaf.readCols (Dynamic.columns col32)) :=
  Dynamic.table code32 rows32

theorem code33 : Leaf.catalogCheck speed33 (Dynamic.columns col33) = true := by decide +kernel
theorem ok33 : Leaf.ValidTable speed33 (Dynamic.line 1140175425 1734018699) (Leaf.readCols (Dynamic.columns col33)) :=
  Dynamic.table code33 rows33

theorem code34 : Leaf.catalogCheck speed34 (Dynamic.columns col34) = true := by decide +kernel
theorem ok34 : Leaf.ValidTable speed34 (Dynamic.line 1140175425 1827487514) (Leaf.readCols (Dynamic.columns col34)) :=
  Dynamic.table code34 rows34

theorem code35 : Leaf.catalogCheck speed35 (Dynamic.columns col35) = true := by decide +kernel
theorem ok35 : Leaf.ValidTable speed35 (Dynamic.line 1140175425 1836305626) (Leaf.readCols (Dynamic.columns col35)) :=
  Dynamic.table code35 rows35

theorem code37 : Leaf.catalogCheck speed37 (Dynamic.columns col37) = true := by decide +kernel
theorem ok37 : Leaf.ValidTable speed37 (Dynamic.line 1147714423 1590989755) (Leaf.readCols (Dynamic.columns col37)) :=
  Dynamic.table code37 rows37

theorem code38 : Leaf.catalogCheck speed38 (Dynamic.columns col38) = true := by decide +kernel
theorem ok38 : Leaf.ValidTable speed38 (Dynamic.line 1147714423 1692113589) (Leaf.readCols (Dynamic.columns col38)) :=
  Dynamic.table code38 rows38

theorem code39 : Leaf.catalogCheck speed39 (Dynamic.columns col39) = true := by decide +kernel
theorem ok39 : Leaf.ValidTable speed39 (Dynamic.line 1224744871 1734018699) (Leaf.readCols (Dynamic.columns col39)) :=
  Dynamic.table code39 rows39

theorem code40 : Leaf.catalogCheck speed40 (Dynamic.columns col40) = true := by decide +kernel
theorem ok40 : Leaf.ValidTable speed40 (Dynamic.line 1224744871 1829417116) (Leaf.readCols (Dynamic.columns col40)) :=
  Dynamic.table code40 rows40

theorem code41 : Leaf.catalogCheck speed41 (Dynamic.columns col41) = true := by decide +kernel
theorem ok41 : Leaf.ValidTable speed41 (Dynamic.line 1224744871 1858063509) (Leaf.readCols (Dynamic.columns col41)) :=
  Dynamic.table code41 rows41

theorem code45 : Leaf.catalogCheck speed45 (Dynamic.columns col45) = true := by decide +kernel
theorem ok45 : Leaf.ValidTable speed45 (Dynamic.line 1255669225 1718343739) (Leaf.readCols (Dynamic.columns col45)) :=
  Dynamic.table code45 rows45

theorem code48 : Leaf.catalogCheck speed48 (Dynamic.columns col48) = true := by decide +kernel
theorem ok48 : Leaf.ValidTable speed48 (Dynamic.line 1294088074 1858063509) (Leaf.readCols (Dynamic.columns col48)) :=
  Dynamic.table code48 rows48

theorem code59 : Leaf.catalogCheck speed59 (Dynamic.columns col59) = true := by decide +kernel
theorem ok59 : Leaf.ValidTable speed59 (Dynamic.line 1508758629 1603855543) (Leaf.readCols (Dynamic.columns col59)) :=
  Dynamic.table code59 rows59

theorem code61 : Leaf.catalogCheck speed61 (Dynamic.columns col61) = true := by decide +kernel
theorem ok61 : Leaf.ValidTable speed61 (Dynamic.line 1536229149 1654826561) (Leaf.readCols (Dynamic.columns col61)) :=
  Dynamic.table code61 rows61

theorem code62 : Leaf.catalogCheck speed62 (Dynamic.columns col62) = true := by decide +kernel
theorem ok62 : Leaf.ValidTable speed62 (Dynamic.line 1536229149 1658401139) (Leaf.readCols (Dynamic.columns col62)) :=
  Dynamic.table code62 rows62

theorem code63 : Leaf.catalogCheck speed63 (Dynamic.columns col63) = true := by decide +kernel
theorem ok63 : Leaf.ValidTable speed63 (Dynamic.line 1536229149 1680246680) (Leaf.readCols (Dynamic.columns col63)) :=
  Dynamic.table code63 rows63

theorem code64 : Leaf.catalogCheck speed64 (Dynamic.columns col64) = true := by decide +kernel
theorem ok64 : Leaf.ValidTable speed64 (Dynamic.line 1536229149 1683800884) (Leaf.readCols (Dynamic.columns col64)) :=
  Dynamic.table code64 rows64

theorem code68 : Leaf.catalogCheck speed68 (Dynamic.columns col68) = true := by decide +kernel
theorem ok68 : Leaf.ValidTable speed68 (Dynamic.line 1635007155 1692113589) (Leaf.readCols (Dynamic.columns col68)) :=
  Dynamic.table code68 rows68

theorem code69 : Leaf.catalogCheck speed69 (Dynamic.columns col69) = true := by decide +kernel
theorem ok69 : Leaf.ValidTable speed69 (Dynamic.line 1645081863 1987534739) (Leaf.readCols (Dynamic.columns col69)) :=
  Dynamic.table code69 rows69

theorem code70 : Leaf.catalogCheck speed70 (Dynamic.columns col70) = true := by decide +kernel
theorem ok70 : Leaf.ValidTable speed70 (Dynamic.line 1654826560 2000000001) (Leaf.readCols (Dynamic.columns col70)) :=
  Dynamic.table code70 rows70

theorem code72 : Leaf.catalogCheck speed72 (Dynamic.columns col72) = true := by decide +kernel
theorem ok72 : Leaf.ValidTable speed72 (Dynamic.line 1680246679 1730672963) (Leaf.readCols (Dynamic.columns col72)) :=
  Dynamic.table code72 rows72

theorem code73 : Leaf.catalogCheck speed73 (Dynamic.columns col73) = true := by decide +kernel
theorem ok73 : Leaf.ValidTable speed73 (Dynamic.line 1680246679 1985252857) (Leaf.readCols (Dynamic.columns col73)) :=
  Dynamic.table code73 rows73

theorem code74 : Leaf.catalogCheck speed74 (Dynamic.columns col74) = true := by decide +kernel
theorem ok74 : Leaf.ValidTable speed74 (Dynamic.line 1683800883 1735276755) (Leaf.readCols (Dynamic.columns col74)) :=
  Dynamic.table code74 rows74

theorem code75 : Leaf.catalogCheck speed75 (Dynamic.columns col75) = true := by decide +kernel
theorem ok75 : Leaf.ValidTable speed75 (Dynamic.line 1683800883 1994789567) (Leaf.readCols (Dynamic.columns col75)) :=
  Dynamic.table code75 rows75

theorem code77 : Leaf.catalogCheck speed77 (Dynamic.columns col77) = true := by decide +kernel
theorem ok77 : Leaf.ValidTable speed77 (Dynamic.line 1715245141 1836305626) (Leaf.readCols (Dynamic.columns col77)) :=
  Dynamic.table code77 rows77

theorem code80 : Leaf.catalogCheck speed80 (Dynamic.columns col80) = true := by decide +kernel
theorem ok80 : Leaf.ValidTable speed80 (Dynamic.line 1767265940 2000000001) (Leaf.readCols (Dynamic.columns col80)) :=
  Dynamic.table code80 rows80

theorem code81 : Leaf.catalogCheck speed81 (Dynamic.columns col81) = true := by decide +kernel
theorem ok81 : Leaf.ValidTable speed81 (Dynamic.line 1773467060 1805321417) (Leaf.readCols (Dynamic.columns col81)) :=
  Dynamic.table code81 rows81

theorem code82 : Leaf.catalogCheck speed82 (Dynamic.columns col82) = true := by decide +kernel
theorem ok82 : Leaf.ValidTable speed82 (Dynamic.line 1773467060 1994789567) (Leaf.readCols (Dynamic.columns col82)) :=
  Dynamic.table code82 rows82

theorem code83 : Leaf.catalogCheck speed83 (Dynamic.columns col83) = true := by decide +kernel
theorem ok83 : Leaf.ValidTable speed83 (Dynamic.line 1773467060 2000000001) (Leaf.readCols (Dynamic.columns col83)) :=
  Dynamic.table code83 rows83

theorem code84 : Leaf.catalogCheck speed84 (Dynamic.columns col84) = true := by decide +kernel
theorem ok84 : Leaf.ValidTable speed84 (Dynamic.line 1792343939 1826608004) (Leaf.readCols (Dynamic.columns col84)) :=
  Dynamic.table code84 rows84

theorem code86 : Leaf.catalogCheck speed86 (Dynamic.columns col86) = true := by decide +kernel
theorem ok86 : Leaf.ValidTable speed86 (Dynamic.line 1793506047 1858063509) (Leaf.readCols (Dynamic.columns col86)) :=
  Dynamic.table code86 rows86

theorem code88 : Leaf.catalogCheck speed88 (Dynamic.columns col88) = true := by decide +kernel
theorem ok88 : Leaf.ValidTable speed88 (Dynamic.line 1818790807 1856340487) (Leaf.readCols (Dynamic.columns col88)) :=
  Dynamic.table code88 rows88

theorem code89 : Leaf.catalogCheck speed89 (Dynamic.columns col89) = true := by decide +kernel
theorem ok89 : Leaf.ValidTable speed89 (Dynamic.line 1818790807 2000000001) (Leaf.readCols (Dynamic.columns col89)) :=
  Dynamic.table code89 rows89

theorem code90 : Leaf.catalogCheck speed90 (Dynamic.columns col90) = true := by decide +kernel
theorem ok90 : Leaf.ValidTable speed90 (Dynamic.line 1829417115 1858063509) (Leaf.readCols (Dynamic.columns col90)) :=
  Dynamic.table code90 rows90

theorem code92 : Leaf.catalogCheck speed92 (Dynamic.columns col92) = true := by decide +kernel
theorem ok92 : Leaf.ValidTable speed92 (Dynamic.line 1985252856 2000000001) (Leaf.readCols (Dynamic.columns col92)) :=
  Dynamic.table code92 rows92

theorem code93 : Leaf.catalogCheck speed93 (Dynamic.columns col93) = true := by decide +kernel
theorem ok93 : Leaf.ValidTable speed93 (Dynamic.line 1994789566 2000000001) (Leaf.readCols (Dynamic.columns col93)) :=
  Dynamic.table code93 rows93

theorem okPage0 : ∀ k, ∃ B, Leaf.ValidTable (words0 k) (Dynamic.line (leftEnds0 k) (rightEnds0 k)) B
  | 0 => ⟨_,ExactPrime.ok2⟩
  | 1 => ⟨_,ExactPrime.ok3⟩
  | 2 => ⟨_,ExactBroad.ok9⟩
  | 3 => ⟨_,ExactSmall05.ok17⟩
  | 4 => ⟨_,ExactSmall05.ok20⟩
  | 5 => ⟨_,ExactPrime.ok7⟩
  | 6 => ⟨_,ExactPrime.ok8⟩
  | 7 => ⟨_,ExactPrime.ok13⟩
  | 8 => ⟨_,ExactPrime.ok15⟩
  | 9 => ⟨_,ExactSmall06.ok46⟩
  | 10 => ⟨_,ok10⟩
  | 11 => ⟨_,ok11⟩
  | 12 => ⟨_,ok12⟩
  | 13 => ⟨_,ok13⟩
  | 14 => ⟨_,ExactSmall06.ok53⟩
  | 15 => ⟨_,ExactSmall05.ok51⟩
  | _+16 => ⟨_,ExactPrime.ok2⟩

theorem okPage1 : ∀ k, ∃ B, Leaf.ValidTable (words1 k) (Dynamic.line (leftEnds1 k) (rightEnds1 k)) B
  | 0 => ⟨_,ok16⟩
  | 1 => ⟨_,ExactSmall05.ok57⟩
  | 2 => ⟨_,ExactPrime.ok18⟩
  | 3 => ⟨_,ok19⟩
  | 4 => ⟨_,ok20⟩
  | 5 => ⟨_,ok21⟩
  | 6 => ⟨_,ok22⟩
  | 7 => ⟨_,ok23⟩
  | 8 => ⟨_,ok24⟩
  | 9 => ⟨_,ExactPrime.ok19⟩
  | 10 => ⟨_,ok26⟩
  | 11 => ⟨_,ExactPrime.ok21⟩
  | 12 => ⟨_,ok28⟩
  | 13 => ⟨_,ok29⟩
  | 14 => ⟨_,ExactUpper.ok42⟩
  | 15 => ⟨_,ok31⟩
  | _+16 => ⟨_,ok16⟩

theorem okPage2 : ∀ k, ∃ B, Leaf.ValidTable (words2 k) (Dynamic.line (leftEnds2 k) (rightEnds2 k)) B
  | 0 => ⟨_,ok32⟩
  | 1 => ⟨_,ok33⟩
  | 2 => ⟨_,ok34⟩
  | 3 => ⟨_,ok35⟩
  | 4 => ⟨_,ExactPrime.ok22⟩
  | 5 => ⟨_,ok37⟩
  | 6 => ⟨_,ok38⟩
  | 7 => ⟨_,ok39⟩
  | 8 => ⟨_,ok40⟩
  | 9 => ⟨_,ok41⟩
  | 10 => ⟨_,ExactPrime.ok24⟩
  | 11 => ⟨_,ExactUpper.ok50⟩
  | 12 => ⟨_,ExactPrime.ok26⟩
  | 13 => ⟨_,ok45⟩
  | 14 => ⟨_,ExactPrime.ok27⟩
  | 15 => ⟨_,ExactBroad.ok56⟩
  | _+16 => ⟨_,ok32⟩

theorem okPage3 : ∀ k, ∃ B, Leaf.ValidTable (words3 k) (Dynamic.line (leftEnds3 k) (rightEnds3 k)) B
  | 0 => ⟨_,ok48⟩
  | 1 => ⟨_,ExactBroad.ok63⟩
  | 2 => ⟨_,ExactSmall06.ok109⟩
  | 3 => ⟨_,ExactSmall05.ok111⟩
  | 4 => ⟨_,ExactPrime.ok31⟩
  | 5 => ⟨_,ExactSmall05.ok117⟩
  | 6 => ⟨_,ExactSmall05.ok118⟩
  | 7 => ⟨_,ExactUpper.ok65⟩
  | 8 => ⟨_,ExactPrime.ok34⟩
  | 9 => ⟨_,ExactBroad.ok77⟩
  | 10 => ⟨_,ExactUpper.ok71⟩
  | 11 => ⟨_,ok59⟩
  | 12 => ⟨_,ExactSmall06.ok135⟩
  | 13 => ⟨_,ok61⟩
  | 14 => ⟨_,ok62⟩
  | 15 => ⟨_,ok63⟩
  | _+16 => ⟨_,ok48⟩

theorem okPage4 : ∀ k, ∃ B, Leaf.ValidTable (words4 k) (Dynamic.line (leftEnds4 k) (rightEnds4 k)) B
  | 0 => ⟨_,ok64⟩
  | 1 => ⟨_,ExactSmall05.ok140⟩
  | 2 => ⟨_,ExactUpper.ok79⟩
  | 3 => ⟨_,ExactSmall05.ok144⟩
  | 4 => ⟨_,ok68⟩
  | 5 => ⟨_,ok69⟩
  | 6 => ⟨_,ok70⟩
  | 7 => ⟨_,ExactPrime.ok40⟩
  | 8 => ⟨_,ok72⟩
  | 9 => ⟨_,ok73⟩
  | 10 => ⟨_,ok74⟩
  | 11 => ⟨_,ok75⟩
  | 12 => ⟨_,ExactPrime.ok42⟩
  | 13 => ⟨_,ok77⟩
  | 14 => ⟨_,ExactSmall06.ok166⟩
  | 15 => ⟨_,ExactSmall05.ok167⟩
  | _+16 => ⟨_,ok64⟩

theorem okPage5 : ∀ k, ∃ B, Leaf.ValidTable (words5 k) (Dynamic.line (leftEnds5 k) (rightEnds5 k)) B
  | 0 => ⟨_,ok80⟩
  | 1 => ⟨_,ok81⟩
  | 2 => ⟨_,ok82⟩
  | 3 => ⟨_,ok83⟩
  | 4 => ⟨_,ok84⟩
  | 5 => ⟨_,ExactBroad.ok103⟩
  | 6 => ⟨_,ok86⟩
  | 7 => ⟨_,ExactSmall06.ok179⟩
  | 8 => ⟨_,ok88⟩
  | 9 => ⟨_,ok89⟩
  | 10 => ⟨_,ok90⟩
  | 11 => ⟨_,ExactPrime.ok50⟩
  | 12 => ⟨_,ok92⟩
  | 13 => ⟨_,ok93⟩
  | _+14 => ⟨_,ok80⟩

theorem pageValid : ∀ j, Lite.Valid (bankPage j)
  | 0 => okPage0
  | 1 => okPage1
  | 2 => okPage2
  | 3 => okPage3
  | 4 => okPage4
  | 5 => okPage5
  | _+6 => okPage0

theorem valid : Lite.Valid bank := fun i => pageValid (Nat.shiftRight i 4) (Nat.land i 15)

def records := (rowsBatch0 ++ (rowsBatch1 ++ (rowsBatch2 ++ (rowsBatch3 ++ []))))
theorem paid : Lite.All bank records := (Lite.append completed0 (Lite.append completed1 (Lite.append completed2 (Lite.append completed3 (show Lite.All bank [] from fun _ h => nomatch h)))))
def included := records.map Lite.key
theorem verified : Regrid.Verified included := Lite.verified (d := bank) valid paid
#print axioms verified

end
end Thomson18.Ordered.ExactSmall07
