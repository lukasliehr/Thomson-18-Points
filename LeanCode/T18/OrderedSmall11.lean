import T18.OrderedBatchBridge
import T18.OrderedSmall11Batch03
import T18.OrderedNorthCatalog
import T18.OrderedPrimeCatalog
import T18.OrderedSmall05
import T18.OrderedSmall07
import T18.OrderedSmall08
import T18.OrderedSmall09
import T18.OrderedSmall10
import T18.OrderedWestCatalog

namespace Thomson18.Ordered.ExactSmall11
noncomputable section
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 30000

theorem code54 : Leaf.catalogCheck speed54 (Dynamic.columns col54) = true := by decide +kernel
theorem ok54 : Leaf.ValidTable speed54 (Dynamic.line 1586583876 1836305626) (Leaf.readCols (Dynamic.columns col54)) :=
  Dynamic.table code54 rows54

theorem code66 : Leaf.catalogCheck speed66 (Dynamic.columns col66) = true := by decide +kernel
theorem ok66 : Leaf.ValidTable speed66 (Dynamic.line 1810299813 1817466758) (Leaf.readCols (Dynamic.columns col66)) :=
  Dynamic.table code66 rows66

theorem code81 : Leaf.catalogCheck speed81 (Dynamic.columns col81) = true := by decide +kernel
theorem ok81 : Leaf.ValidTable speed81 (Dynamic.line 1995301707 2000000001) (Leaf.readCols (Dynamic.columns col81)) :=
  Dynamic.table code81 rows81

theorem okPage0 : ∀ k, ∃ B, Leaf.ValidTable (words0 k) (Dynamic.line (leftEnds0 k) (rightEnds0 k)) B
  | 0 => ⟨_,ExactPrime.ok0⟩
  | 1 => ⟨_,ExactPrime.ok1⟩
  | 2 => ⟨_,ExactPrime.ok2⟩
  | 3 => ⟨_,ExactPrime.ok3⟩
  | 4 => ⟨_,ExactPrime.ok4⟩
  | 5 => ⟨_,ExactPrime.ok5⟩
  | 6 => ⟨_,ExactPrime.ok6⟩
  | 7 => ⟨_,ExactPrime.ok7⟩
  | 8 => ⟨_,ExactPrime.ok8⟩
  | 9 => ⟨_,ExactPrime.ok9⟩
  | 10 => ⟨_,ExactPrime.ok10⟩
  | 11 => ⟨_,ExactPrime.ok11⟩
  | 12 => ⟨_,ExactPrime.ok12⟩
  | 13 => ⟨_,ExactPrime.ok13⟩
  | 14 => ⟨_,ExactPrime.ok14⟩
  | 15 => ⟨_,ExactPrime.ok15⟩
  | _+16 => ⟨_,ExactPrime.ok0⟩

theorem okPage1 : ∀ k, ∃ B, Leaf.ValidTable (words1 k) (Dynamic.line (leftEnds1 k) (rightEnds1 k)) B
  | 0 => ⟨_,ExactNorth.ok19⟩
  | 1 => ⟨_,ExactPrime.ok16⟩
  | 2 => ⟨_,ExactPrime.ok17⟩
  | 3 => ⟨_,ExactNorth.ok21⟩
  | 4 => ⟨_,ExactPrime.ok18⟩
  | 5 => ⟨_,ExactSmall07.ok20⟩
  | 6 => ⟨_,ExactSmall07.ok21⟩
  | 7 => ⟨_,ExactSmall09.ok30⟩
  | 8 => ⟨_,ExactSmall07.ok24⟩
  | 9 => ⟨_,ExactWest.ok24⟩
  | 10 => ⟨_,ExactNorth.ok23⟩
  | 11 => ⟨_,ExactPrime.ok19⟩
  | 12 => ⟨_,ExactPrime.ok20⟩
  | 13 => ⟨_,ExactPrime.ok21⟩
  | 14 => ⟨_,ExactSmall07.ok34⟩
  | 15 => ⟨_,ExactSmall07.ok35⟩
  | _+16 => ⟨_,ExactNorth.ok19⟩

theorem okPage2 : ∀ k, ∃ B, Leaf.ValidTable (words2 k) (Dynamic.line (leftEnds2 k) (rightEnds2 k)) B
  | 0 => ⟨_,ExactPrime.ok22⟩
  | 1 => ⟨_,ExactPrime.ok23⟩
  | 2 => ⟨_,ExactSmall10.ok73⟩
  | 3 => ⟨_,ExactSmall07.ok41⟩
  | 4 => ⟨_,ExactPrime.ok24⟩
  | 5 => ⟨_,ExactPrime.ok25⟩
  | 6 => ⟨_,ExactPrime.ok26⟩
  | 7 => ⟨_,ExactPrime.ok27⟩
  | 8 => ⟨_,ExactPrime.ok28⟩
  | 9 => ⟨_,ExactPrime.ok29⟩
  | 10 => ⟨_,ExactPrime.ok31⟩
  | 11 => ⟨_,ExactPrime.ok32⟩
  | 12 => ⟨_,ExactPrime.ok33⟩
  | 13 => ⟨_,ExactPrime.ok34⟩
  | 14 => ⟨_,ExactSmall09.ok107⟩
  | 15 => ⟨_,ExactSmall07.ok63⟩
  | _+16 => ⟨_,ExactPrime.ok22⟩

theorem okPage3 : ∀ k, ∃ B, Leaf.ValidTable (words3 k) (Dynamic.line (leftEnds3 k) (rightEnds3 k)) B
  | 0 => ⟨_,ExactSmall07.ok64⟩
  | 1 => ⟨_,ExactPrime.ok35⟩
  | 2 => ⟨_,ExactPrime.ok36⟩
  | 3 => ⟨_,ExactPrime.ok37⟩
  | 4 => ⟨_,ExactSmall05.ok144⟩
  | 5 => ⟨_,ExactPrime.ok38⟩
  | 6 => ⟨_,ok54⟩
  | 7 => ⟨_,ExactPrime.ok39⟩
  | 8 => ⟨_,ExactPrime.ok40⟩
  | 9 => ⟨_,ExactPrime.ok41⟩
  | 10 => ⟨_,ExactPrime.ok42⟩
  | 11 => ⟨_,ExactSmall10.ok162⟩
  | 12 => ⟨_,ExactSmall08.ok150⟩
  | 13 => ⟨_,ExactSmall07.ok77⟩
  | 14 => ⟨_,ExactSmall10.ok169⟩
  | 15 => ⟨_,ExactSmall08.ok155⟩
  | _+16 => ⟨_,ExactSmall07.ok64⟩

theorem okPage4 : ∀ k, ∃ B, Leaf.ValidTable (words4 k) (Dynamic.line (leftEnds4 k) (rightEnds4 k)) B
  | 0 => ⟨_,ExactNorth.ok55⟩
  | 1 => ⟨_,ExactNorth.ok56⟩
  | 2 => ⟨_,ok66⟩
  | 3 => ⟨_,ExactPrime.ok44⟩
  | 4 => ⟨_,ExactPrime.ok45⟩
  | 5 => ⟨_,ExactPrime.ok46⟩
  | 6 => ⟨_,ExactPrime.ok47⟩
  | 7 => ⟨_,ExactPrime.ok48⟩
  | 8 => ⟨_,ExactPrime.ok49⟩
  | 9 => ⟨_,ExactPrime.ok50⟩
  | 10 => ⟨_,ExactPrime.ok51⟩
  | 11 => ⟨_,ExactPrime.ok52⟩
  | 12 => ⟨_,ExactPrime.ok53⟩
  | 13 => ⟨_,ExactPrime.ok54⟩
  | 14 => ⟨_,ExactSmall07.ok92⟩
  | 15 => ⟨_,ExactSmall08.ok208⟩
  | _+16 => ⟨_,ExactNorth.ok55⟩

theorem okPage5 : ∀ k, ∃ B, Leaf.ValidTable (words5 k) (Dynamic.line (leftEnds5 k) (rightEnds5 k)) B
  | 0 => ⟨_,ExactSmall07.ok93⟩
  | 1 => ⟨_,ok81⟩
  | _+2 => ⟨_,ExactSmall07.ok93⟩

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
end Thomson18.Ordered.ExactSmall11
