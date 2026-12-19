import T18.OrderedBatchBridge
import T18.OrderedSmall12Batch03
import T18.OrderedBroad
import T18.OrderedCentralCatalog
import T18.OrderedEastCatalog
import T18.OrderedNorthCatalog
import T18.OrderedPrimeCatalog
import T18.OrderedSmall04
import T18.OrderedSmall05
import T18.OrderedSmall06
import T18.OrderedSmall07
import T18.OrderedSmall08
import T18.OrderedSmall09
import T18.OrderedSmall10
import T18.OrderedSmall11
import T18.OrderedUpperCatalog
import T18.OrderedWestCatalog

namespace Thomson18.Ordered.ExactSmall12
noncomputable section
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 30000

theorem code30 : Leaf.catalogCheck speed30 (Dynamic.columns col30) = true := by decide +kernel
theorem ok30 : Leaf.ValidTable speed30 (Dynamic.line 1140175425 1344160327) (Leaf.readCols (Dynamic.columns col30)) :=
  Dynamic.table code30 rows30

theorem code67 : Leaf.catalogCheck speed67 (Dynamic.columns col67) = true := by decide +kernel
theorem ok67 : Leaf.ValidTable speed67 (Dynamic.line 1224744871 1294088075) (Leaf.readCols (Dynamic.columns col67)) :=
  Dynamic.table code67 rows67

theorem code69 : Leaf.catalogCheck speed69 (Dynamic.columns col69) = true := by decide +kernel
theorem ok69 : Leaf.ValidTable speed69 (Dynamic.line 1224744871 1359693710) (Leaf.readCols (Dynamic.columns col69)) :=
  Dynamic.table code69 rows69

theorem code117 : Leaf.catalogCheck speed117 (Dynamic.columns col117) = true := by decide +kernel
theorem ok117 : Leaf.ValidTable speed117 (Dynamic.line 1432603435 1603855543) (Leaf.readCols (Dynamic.columns col117)) :=
  Dynamic.table code117 rows117

theorem code136 : Leaf.catalogCheck speed136 (Dynamic.columns col136) = true := by decide +kernel
theorem ok136 : Leaf.ValidTable speed136 (Dynamic.line 1586583876 1590989755) (Leaf.readCols (Dynamic.columns col136)) :=
  Dynamic.table code136 rows136

theorem code137 : Leaf.catalogCheck speed137 (Dynamic.columns col137) = true := by decide +kernel
theorem ok137 : Leaf.ValidTable speed137 (Dynamic.line 1586583876 1696245383) (Leaf.readCols (Dynamic.columns col137)) :=
  Dynamic.table code137 rows137

theorem code140 : Leaf.catalogCheck speed140 (Dynamic.columns col140) = true := by decide +kernel
theorem ok140 : Leaf.ValidTable speed140 (Dynamic.line 1603855542 1836305626) (Leaf.readCols (Dynamic.columns col140)) :=
  Dynamic.table code140 rows140

theorem code147 : Leaf.catalogCheck speed147 (Dynamic.columns col147) = true := by decide +kernel
theorem ok147 : Leaf.ValidTable speed147 (Dynamic.line 1655918444 1836305626) (Leaf.readCols (Dynamic.columns col147)) :=
  Dynamic.table code147 rows147

theorem code148 : Leaf.catalogCheck speed148 (Dynamic.columns col148) = true := by decide +kernel
theorem ok148 : Leaf.ValidTable speed148 (Dynamic.line 1658064881 1836305626) (Leaf.readCols (Dynamic.columns col148)) :=
  Dynamic.table code148 rows148

theorem code155 : Leaf.catalogCheck speed155 (Dynamic.columns col155) = true := by decide +kernel
theorem ok155 : Leaf.ValidTable speed155 (Dynamic.line 1680246679 1767265941) (Leaf.readCols (Dynamic.columns col155)) :=
  Dynamic.table code155 rows155

theorem code159 : Leaf.catalogCheck speed159 (Dynamic.columns col159) = true := by decide +kernel
theorem ok159 : Leaf.ValidTable speed159 (Dynamic.line 1683800883 1773467061) (Leaf.readCols (Dynamic.columns col159)) :=
  Dynamic.table code159 rows159

theorem code192 : Leaf.catalogCheck speed192 (Dynamic.columns col192) = true := by decide +kernel
theorem ok192 : Leaf.ValidTable speed192 (Dynamic.line 1794435844 1837389453) (Leaf.readCols (Dynamic.columns col192)) :=
  Dynamic.table code192 rows192

theorem code194 : Leaf.catalogCheck speed194 (Dynamic.columns col194) = true := by decide +kernel
theorem ok194 : Leaf.ValidTable speed194 (Dynamic.line 1802549698 1828437972) (Leaf.readCols (Dynamic.columns col194)) :=
  Dynamic.table code194 rows194

theorem code199 : Leaf.catalogCheck speed199 (Dynamic.columns col199) = true := by decide +kernel
theorem ok199 : Leaf.ValidTable speed199 (Dynamic.line 1828437971 1832808069) (Leaf.readCols (Dynamic.columns col199)) :=
  Dynamic.table code199 rows199

theorem code202 : Leaf.catalogCheck speed202 (Dynamic.columns col202) = true := by decide +kernel
theorem ok202 : Leaf.ValidTable speed202 (Dynamic.line 1837389452 1861182420) (Leaf.readCols (Dynamic.columns col202)) :=
  Dynamic.table code202 rows202

theorem okPage0 : ∀ k, ∃ B, Leaf.ValidTable (words0 k) (Dynamic.line (leftEnds0 k) (rightEnds0 k)) B
  | 0 => ⟨_,ExactPrime.ok2⟩
  | 1 => ⟨_,ExactWest.ok3⟩
  | 2 => ⟨_,ExactPrime.ok3⟩
  | 3 => ⟨_,ExactNorth.ok5⟩
  | 4 => ⟨_,ExactBroad.ok9⟩
  | 5 => ⟨_,ExactSmall09.ok6⟩
  | 6 => ⟨_,ExactSmall05.ok17⟩
  | 7 => ⟨_,ExactCentral.ok8⟩
  | 8 => ⟨_,ExactSmall05.ok20⟩
  | 9 => ⟨_,ExactCentral.ok9⟩
  | 10 => ⟨_,ExactSmall08.ok22⟩
  | 11 => ⟨_,ExactPrime.ok7⟩
  | 12 => ⟨_,ExactPrime.ok8⟩
  | 13 => ⟨_,ExactWest.ok10⟩
  | 14 => ⟨_,ExactPrime.ok10⟩
  | 15 => ⟨_,ExactUpper.ok20⟩
  | _+16 => ⟨_,ExactPrime.ok2⟩

theorem okPage1 : ∀ k, ∃ B, Leaf.ValidTable (words1 k) (Dynamic.line (leftEnds1 k) (rightEnds1 k)) B
  | 0 => ⟨_,ExactPrime.ok11⟩
  | 1 => ⟨_,ExactPrime.ok13⟩
  | 2 => ⟨_,ExactCentral.ok22⟩
  | 3 => ⟨_,ExactPrime.ok15⟩
  | 4 => ⟨_,ExactSmall04.ok39⟩
  | 5 => ⟨_,ExactPrime.ok16⟩
  | 6 => ⟨_,ExactSmall05.ok57⟩
  | 7 => ⟨_,ExactPrime.ok18⟩
  | 8 => ⟨_,ExactSmall07.ok19⟩
  | 9 => ⟨_,ExactSmall10.ok36⟩
  | 10 => ⟨_,ExactSmall10.ok37⟩
  | 11 => ⟨_,ExactSmall07.ok20⟩
  | 12 => ⟨_,ExactSmall07.ok23⟩
  | 13 => ⟨_,ExactSmall10.ok41⟩
  | 14 => ⟨_,ok30⟩
  | 15 => ⟨_,ExactEast.ok23⟩
  | _+16 => ⟨_,ExactPrime.ok11⟩

theorem okPage2 : ∀ k, ∃ B, Leaf.ValidTable (words2 k) (Dynamic.line (leftEnds2 k) (rightEnds2 k)) B
  | 0 => ⟨_,ExactBroad.ok32⟩
  | 1 => ⟨_,ExactPrime.ok19⟩
  | 2 => ⟨_,ExactWest.ok27⟩
  | 3 => ⟨_,ExactPrime.ok20⟩
  | 4 => ⟨_,ExactSmall07.ok26⟩
  | 5 => ⟨_,ExactSmall08.ok58⟩
  | 6 => ⟨_,ExactPrime.ok21⟩
  | 7 => ⟨_,ExactSmall07.ok28⟩
  | 8 => ⟨_,ExactSmall07.ok29⟩
  | 9 => ⟨_,ExactSmall09.ok40⟩
  | 10 => ⟨_,ExactUpper.ok42⟩
  | 11 => ⟨_,ExactSmall07.ok31⟩
  | 12 => ⟨_,ExactSmall09.ok43⟩
  | 13 => ⟨_,ExactSmall10.ok56⟩
  | 14 => ⟨_,ExactSmall07.ok32⟩
  | 15 => ⟨_,ExactSmall09.ok45⟩
  | _+16 => ⟨_,ExactBroad.ok32⟩

theorem okPage3 : ∀ k, ∃ B, Leaf.ValidTable (words3 k) (Dynamic.line (leftEnds3 k) (rightEnds3 k)) B
  | 0 => ⟨_,ExactSmall10.ok58⟩
  | 1 => ⟨_,ExactSmall10.ok59⟩
  | 2 => ⟨_,ExactSmall09.ok46⟩
  | 3 => ⟨_,ExactSmall10.ok60⟩
  | 4 => ⟨_,ExactSmall09.ok47⟩
  | 5 => ⟨_,ExactSmall07.ok33⟩
  | 6 => ⟨_,ExactSmall10.ok62⟩
  | 7 => ⟨_,ExactSmall07.ok34⟩
  | 8 => ⟨_,ExactSmall09.ok49⟩
  | 9 => ⟨_,ExactSmall07.ok35⟩
  | 10 => ⟨_,ExactPrime.ok22⟩
  | 11 => ⟨_,ExactSmall07.ok37⟩
  | 12 => ⟨_,ExactCentral.ok40⟩
  | 13 => ⟨_,ExactBroad.ok41⟩
  | 14 => ⟨_,ExactSmall07.ok38⟩
  | 15 => ⟨_,ExactSmall09.ok55⟩
  | _+16 => ⟨_,ExactSmall10.ok58⟩

theorem okPage4 : ∀ k, ∃ B, Leaf.ValidTable (words4 k) (Dynamic.line (leftEnds4 k) (rightEnds4 k)) B
  | 0 => ⟨_,ExactSmall09.ok56⟩
  | 1 => ⟨_,ExactPrime.ok23⟩
  | 2 => ⟨_,ExactUpper.ok47⟩
  | 3 => ⟨_,ok67⟩
  | 4 => ⟨_,ExactSmall08.ok73⟩
  | 5 => ⟨_,ok69⟩
  | 6 => ⟨_,ExactSmall07.ok39⟩
  | 7 => ⟨_,ExactSmall10.ok76⟩
  | 8 => ⟨_,ExactSmall07.ok40⟩
  | 9 => ⟨_,ExactSmall07.ok41⟩
  | 10 => ⟨_,ExactWest.ok32⟩
  | 11 => ⟨_,ExactPrime.ok24⟩
  | 12 => ⟨_,ExactWest.ok34⟩
  | 13 => ⟨_,ExactPrime.ok25⟩
  | 14 => ⟨_,ExactUpper.ok50⟩
  | 15 => ⟨_,ExactSmall08.ok80⟩
  | _+16 => ⟨_,ExactSmall09.ok56⟩

theorem okPage5 : ∀ k, ∃ B, Leaf.ValidTable (words5 k) (Dynamic.line (leftEnds5 k) (rightEnds5 k)) B
  | 0 => ⟨_,ExactSmall09.ok68⟩
  | 1 => ⟨_,ExactSmall08.ok82⟩
  | 2 => ⟨_,ExactPrime.ok26⟩
  | 3 => ⟨_,ExactSmall07.ok45⟩
  | 4 => ⟨_,ExactBroad.ok53⟩
  | 5 => ⟨_,ExactSmall08.ok86⟩
  | 6 => ⟨_,ExactSmall09.ok72⟩
  | 7 => ⟨_,ExactCentral.ok48⟩
  | 8 => ⟨_,ExactSmall10.ok88⟩
  | 9 => ⟨_,ExactSmall10.ok89⟩
  | 10 => ⟨_,ExactSmall10.ok90⟩
  | 11 => ⟨_,ExactPrime.ok27⟩
  | 12 => ⟨_,ExactWest.ok38⟩
  | 13 => ⟨_,ExactBroad.ok56⟩
  | 14 => ⟨_,ExactBroad.ok57⟩
  | 15 => ⟨_,ExactNorth.ok35⟩
  | _+16 => ⟨_,ExactSmall09.ok68⟩

theorem okPage6 : ∀ k, ∃ B, Leaf.ValidTable (words6 k) (Dynamic.line (leftEnds6 k) (rightEnds6 k)) B
  | 0 => ⟨_,ExactSmall08.ok94⟩
  | 1 => ⟨_,ExactSmall09.ok79⟩
  | 2 => ⟨_,ExactSmall07.ok48⟩
  | 3 => ⟨_,ExactBroad.ok63⟩
  | 4 => ⟨_,ExactPrime.ok29⟩
  | 5 => ⟨_,ExactWest.ok41⟩
  | 6 => ⟨_,ExactSmall08.ok103⟩
  | 7 => ⟨_,ExactSmall05.ok111⟩
  | 8 => ⟨_,ExactPrime.ok31⟩
  | 9 => ⟨_,ExactWest.ok43⟩
  | 10 => ⟨_,ExactPrime.ok32⟩
  | 11 => ⟨_,ExactSmall09.ok88⟩
  | 12 => ⟨_,ExactNorth.ok39⟩
  | 13 => ⟨_,ExactSmall05.ok117⟩
  | 14 => ⟨_,ExactSmall08.ok111⟩
  | 15 => ⟨_,ExactSmall09.ok93⟩
  | _+16 => ⟨_,ExactSmall08.ok94⟩

theorem okPage7 : ∀ k, ∃ B, Leaf.ValidTable (words7 k) (Dynamic.line (leftEnds7 k) (rightEnds7 k)) B
  | 0 => ⟨_,ExactUpper.ok65⟩
  | 1 => ⟨_,ExactSmall10.ok114⟩
  | 2 => ⟨_,ExactBroad.ok70⟩
  | 3 => ⟨_,ExactBroad.ok72⟩
  | 4 => ⟨_,ExactPrime.ok33⟩
  | 5 => ⟨_,ok117⟩
  | 6 => ⟨_,ExactWest.ok46⟩
  | 7 => ⟨_,ExactSmall09.ok97⟩
  | 8 => ⟨_,ExactPrime.ok34⟩
  | 9 => ⟨_,ExactCentral.ok65⟩
  | 10 => ⟨_,ExactBroad.ok77⟩
  | 11 => ⟨_,ExactUpper.ok71⟩
  | 12 => ⟨_,ExactNorth.ok43⟩
  | 13 => ⟨_,ExactSmall10.ok123⟩
  | 14 => ⟨_,ExactSmall07.ok62⟩
  | 15 => ⟨_,ExactSmall10.ok127⟩
  | _+16 => ⟨_,ExactUpper.ok65⟩

theorem okPage8 : ∀ k, ∃ B, Leaf.ValidTable (words8 k) (Dynamic.line (leftEnds8 k) (rightEnds8 k)) B
  | 0 => ⟨_,ExactSmall07.ok64⟩
  | 1 => ⟨_,ExactSmall05.ok140⟩
  | 2 => ⟨_,ExactUpper.ok77⟩
  | 3 => ⟨_,ExactSmall08.ok136⟩
  | 4 => ⟨_,ExactSmall09.ok110⟩
  | 5 => ⟨_,ExactUpper.ok79⟩
  | 6 => ⟨_,ExactSmall09.ok112⟩
  | 7 => ⟨_,ExactSmall05.ok144⟩
  | 8 => ⟨_,ok136⟩
  | 9 => ⟨_,ok137⟩
  | 10 => ⟨_,ExactSmall04.ok126⟩
  | 11 => ⟨_,ExactUpper.ok83⟩
  | 12 => ⟨_,ok140⟩
  | 13 => ⟨_,ExactNorth.ok49⟩
  | 14 => ⟨_,ExactSmall10.ok144⟩
  | 15 => ⟨_,ExactSmall07.ok69⟩
  | _+16 => ⟨_,ExactSmall07.ok64⟩

theorem okPage9 : ∀ k, ∃ B, Leaf.ValidTable (words9 k) (Dynamic.line (leftEnds9 k) (rightEnds9 k)) B
  | 0 => ⟨_,ExactEast.ok49⟩
  | 1 => ⟨_,ExactSmall07.ok70⟩
  | 2 => ⟨_,ExactSmall10.ok148⟩
  | 3 => ⟨_,ok147⟩
  | 4 => ⟨_,ok148⟩
  | 5 => ⟨_,ExactPrime.ok40⟩
  | 6 => ⟨_,ExactSmall10.ok150⟩
  | 7 => ⟨_,ExactSmall08.ok147⟩
  | 8 => ⟨_,ExactSmall09.ok126⟩
  | 9 => ⟨_,ExactSmall09.ok127⟩
  | 10 => ⟨_,ExactSmall09.ok129⟩
  | 11 => ⟨_,ok155⟩
  | 12 => ⟨_,ExactSmall07.ok73⟩
  | 13 => ⟨_,ExactSmall10.ok157⟩
  | 14 => ⟨_,ExactSmall07.ok74⟩
  | 15 => ⟨_,ok159⟩
  | _+16 => ⟨_,ExactEast.ok49⟩

theorem okPage10 : ∀ k, ∃ B, Leaf.ValidTable (words10 k) (Dynamic.line (leftEnds10 k) (rightEnds10 k)) B
  | 0 => ⟨_,ExactSmall07.ok75⟩
  | 1 => ⟨_,ExactSmall10.ok159⟩
  | 2 => ⟨_,ExactPrime.ok42⟩
  | 3 => ⟨_,ExactSmall09.ok135⟩
  | 4 => ⟨_,ExactBroad.ok92⟩
  | 5 => ⟨_,ExactSmall09.ok136⟩
  | 6 => ⟨_,ExactSmall10.ok164⟩
  | 7 => ⟨_,ExactSmall10.ok165⟩
  | 8 => ⟨_,ExactSmall09.ok137⟩
  | 9 => ⟨_,ExactSmall10.ok168⟩
  | 10 => ⟨_,ExactSmall10.ok170⟩
  | 11 => ⟨_,ExactBroad.ok93⟩
  | 12 => ⟨_,ExactSmall09.ok138⟩
  | 13 => ⟨_,ExactSmall08.ok162⟩
  | 14 => ⟨_,ExactSmall08.ok163⟩
  | 15 => ⟨_,ExactSmall08.ok164⟩
  | _+16 => ⟨_,ExactSmall07.ok75⟩

theorem okPage11 : ∀ k, ∃ B, Leaf.ValidTable (words11 k) (Dynamic.line (leftEnds11 k) (rightEnds11 k)) B
  | 0 => ⟨_,ExactSmall08.ok165⟩
  | 1 => ⟨_,ExactCentral.ok86⟩
  | 2 => ⟨_,ExactBroad.ok99⟩
  | 3 => ⟨_,ExactSmall06.ok166⟩
  | 4 => ⟨_,ExactSmall05.ok167⟩
  | 5 => ⟨_,ExactSmall07.ok80⟩
  | 6 => ⟨_,ExactSmall10.ok178⟩
  | 7 => ⟨_,ExactSmall08.ok171⟩
  | 8 => ⟨_,ExactSmall07.ok82⟩
  | 9 => ⟨_,ExactSmall07.ok83⟩
  | 10 => ⟨_,ExactSmall04.ok145⟩
  | 11 => ⟨_,ExactSmall04.ok146⟩
  | 12 => ⟨_,ExactBroad.ok102⟩
  | 13 => ⟨_,ExactSmall09.ok150⟩
  | 14 => ⟨_,ExactBroad.ok103⟩
  | 15 => ⟨_,ExactSmall07.ok86⟩
  | _+16 => ⟨_,ExactSmall08.ok165⟩

theorem okPage12 : ∀ k, ∃ B, Leaf.ValidTable (words12 k) (Dynamic.line (leftEnds12 k) (rightEnds12 k)) B
  | 0 => ⟨_,ok192⟩
  | 1 => ⟨_,ExactSmall08.ok179⟩
  | 2 => ⟨_,ok194⟩
  | 3 => ⟨_,ExactNorth.ok56⟩
  | 4 => ⟨_,ExactSmall08.ok185⟩
  | 5 => ⟨_,ExactBroad.ok106⟩
  | 6 => ⟨_,ExactSmall07.ok89⟩
  | 7 => ⟨_,ok199⟩
  | 8 => ⟨_,ExactSmall07.ok90⟩
  | 9 => ⟨_,ExactNorth.ok62⟩
  | 10 => ⟨_,ok202⟩
  | 11 => ⟨_,ExactBroad.ok111⟩
  | 12 => ⟨_,ExactPrime.ok50⟩
  | 13 => ⟨_,ExactUpper.ok115⟩
  | 14 => ⟨_,ExactPrime.ok52⟩
  | 15 => ⟨_,ExactPrime.ok54⟩
  | _+16 => ⟨_,ok192⟩

theorem okPage13 : ∀ k, ∃ B, Leaf.ValidTable (words13 k) (Dynamic.line (leftEnds13 k) (rightEnds13 k)) B
  | 0 => ⟨_,ExactSmall11.ok81⟩
  | _+1 => ⟨_,ExactSmall11.ok81⟩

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
  | 11 => okPage11
  | 12 => okPage12
  | 13 => okPage13
  | _+14 => okPage0

theorem valid : Lite.Valid bank := fun i => pageValid (Nat.shiftRight i 4) (Nat.land i 15)

def records := (rowsBatch0 ++ (rowsBatch1 ++ (rowsBatch2 ++ (rowsBatch3 ++ []))))
theorem paid : Lite.All bank records := (Lite.append completed0 (Lite.append completed1 (Lite.append completed2 (Lite.append completed3 (show Lite.All bank [] from fun _ h => nomatch h)))))
def included := records.map Lite.key
theorem verified : Regrid.Verified included := Lite.verified (d := bank) valid paid
#print axioms verified

end
end Thomson18.Ordered.ExactSmall12
