import T18.OrderedBatchBridge
import T18.OrderedMiddleBatch03
import T18.OrderedCentralCatalog
import T18.OrderedEastCatalog
import T18.OrderedLateCatalog
import T18.OrderedNorthCatalog
import T18.OrderedPrimeCatalog
import T18.OrderedUpperCatalog
import T18.OrderedWestCatalog

namespace Thomson18.Ordered.ExactMiddle
noncomputable section
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 30000

theorem code55 : Leaf.catalogCheck speed55 (Dynamic.columns col55) = true := by decide +kernel
theorem ok55 : Leaf.ValidTable speed55 (Dynamic.line 1673339742 1685842785) (Leaf.readCols (Dynamic.columns col55)) :=
  Dynamic.table code55 rows55

theorem code58 : Leaf.catalogCheck speed58 (Dynamic.columns col58) = true := by decide +kernel
theorem ok58 : Leaf.ValidTable speed58 (Dynamic.line 1754203210 1822423909) (Leaf.readCols (Dynamic.columns col58)) :=
  Dynamic.table code58 rows58

theorem code60 : Leaf.catalogCheck speed60 (Dynamic.columns col60) = true := by decide +kernel
theorem ok60 : Leaf.ValidTable speed60 (Dynamic.line 1802549698 1832808069) (Leaf.readCols (Dynamic.columns col60)) :=
  Dynamic.table code60 rows60

theorem code72 : Leaf.catalogCheck speed72 (Dynamic.columns col72) = true := by decide +kernel
theorem ok72 : Leaf.ValidTable speed72 (Dynamic.line 1840317087 1856547060) (Leaf.readCols (Dynamic.columns col72)) :=
  Dynamic.table code72 rows72

theorem code73 : Leaf.catalogCheck speed73 (Dynamic.columns col73) = true := by decide +kernel
theorem ok73 : Leaf.ValidTable speed73 (Dynamic.line 1840317087 1894404124) (Leaf.readCols (Dynamic.columns col73)) :=
  Dynamic.table code73 rows73

theorem code76 : Leaf.catalogCheck speed76 (Dynamic.columns col76) = true := by decide +kernel
theorem ok76 : Leaf.ValidTable speed76 (Dynamic.line 1857624015 1869964434) (Leaf.readCols (Dynamic.columns col76)) :=
  Dynamic.table code76 rows76

theorem code77 : Leaf.catalogCheck speed77 (Dynamic.columns col77) = true := by decide +kernel
theorem ok77 : Leaf.ValidTable speed77 (Dynamic.line 1858627665 1864536618) (Leaf.readCols (Dynamic.columns col77)) :=
  Dynamic.table code77 rows77

theorem code82 : Leaf.catalogCheck speed82 (Dynamic.columns col82) = true := by decide +kernel
theorem ok82 : Leaf.ValidTable speed82 (Dynamic.line 1907878402 1913635284) (Leaf.readCols (Dynamic.columns col82)) :=
  Dynamic.table code82 rows82

theorem valid : ∀ k, ∃ B, Leaf.ValidTable (words k) (Dynamic.line (leftEnds k) (rightEnds k)) B
  | 0 => ⟨_,ExactPrime.ok0⟩
  | 1 => ⟨_,ExactPrime.ok1⟩
  | 2 => ⟨_,ExactPrime.ok2⟩
  | 3 => ⟨_,ExactWest.ok3⟩
  | 4 => ⟨_,ExactPrime.ok3⟩
  | 5 => ⟨_,ExactPrime.ok5⟩
  | 6 => ⟨_,ExactPrime.ok6⟩
  | 7 => ⟨_,ExactCentral.ok8⟩
  | 8 => ⟨_,ExactCentral.ok9⟩
  | 9 => ⟨_,ExactPrime.ok8⟩
  | 10 => ⟨_,ExactWest.ok10⟩
  | 11 => ⟨_,ExactWest.ok11⟩
  | 12 => ⟨_,ExactPrime.ok12⟩
  | 13 => ⟨_,ExactPrime.ok13⟩
  | 14 => ⟨_,ExactWest.ok17⟩
  | 15 => ⟨_,ExactCentral.ok22⟩
  | 16 => ⟨_,ExactPrime.ok14⟩
  | 17 => ⟨_,ExactPrime.ok15⟩
  | 18 => ⟨_,ExactPrime.ok16⟩
  | 19 => ⟨_,ExactLate.ok21⟩
  | 20 => ⟨_,ExactPrime.ok17⟩
  | 21 => ⟨_,ExactPrime.ok18⟩
  | 22 => ⟨_,ExactWest.ok24⟩
  | 23 => ⟨_,ExactEast.ok23⟩
  | 24 => ⟨_,ExactPrime.ok19⟩
  | 25 => ⟨_,ExactWest.ok27⟩
  | 26 => ⟨_,ExactPrime.ok21⟩
  | 27 => ⟨_,ExactPrime.ok22⟩
  | 28 => ⟨_,ExactCentral.ok40⟩
  | 29 => ⟨_,ExactWest.ok32⟩
  | 30 => ⟨_,ExactPrime.ok24⟩
  | 31 => ⟨_,ExactWest.ok34⟩
  | 32 => ⟨_,ExactPrime.ok25⟩
  | 33 => ⟨_,ExactPrime.ok26⟩
  | 34 => ⟨_,ExactCentral.ok48⟩
  | 35 => ⟨_,ExactPrime.ok27⟩
  | 36 => ⟨_,ExactWest.ok38⟩
  | 37 => ⟨_,ExactWest.ok41⟩
  | 38 => ⟨_,ExactPrime.ok31⟩
  | 39 => ⟨_,ExactWest.ok43⟩
  | 40 => ⟨_,ExactPrime.ok32⟩
  | 41 => ⟨_,ExactWest.ok46⟩
  | 42 => ⟨_,ExactPrime.ok34⟩
  | 43 => ⟨_,ExactCentral.ok65⟩
  | 44 => ⟨_,ExactPrime.ok35⟩
  | 45 => ⟨_,ExactWest.ok49⟩
  | 46 => ⟨_,ExactPrime.ok36⟩
  | 47 => ⟨_,ExactPrime.ok37⟩
  | 48 => ⟨_,ExactUpper.ok77⟩
  | 49 => ⟨_,ExactPrime.ok38⟩
  | 50 => ⟨_,ExactCentral.ok77⟩
  | 51 => ⟨_,ExactPrime.ok39⟩
  | 52 => ⟨_,ExactPrime.ok40⟩
  | 53 => ⟨_,ExactPrime.ok41⟩
  | 54 => ⟨_,ExactWest.ok56⟩
  | 55 => ⟨_,ok55⟩
  | 56 => ⟨_,ExactPrime.ok42⟩
  | 57 => ⟨_,ExactLate.ok59⟩
  | 58 => ⟨_,ok58⟩
  | 59 => ⟨_,ExactCentral.ok86⟩
  | 60 => ⟨_,ok60⟩
  | 61 => ⟨_,ExactNorth.ok56⟩
  | 62 => ⟨_,ExactPrime.ok44⟩
  | 63 => ⟨_,ExactWest.ok65⟩
  | 64 => ⟨_,ExactCentral.ok97⟩
  | 65 => ⟨_,ExactPrime.ok45⟩
  | 66 => ⟨_,ExactPrime.ok46⟩
  | 67 => ⟨_,ExactWest.ok68⟩
  | 68 => ⟨_,ExactPrime.ok47⟩
  | 69 => ⟨_,ExactNorth.ok62⟩
  | 70 => ⟨_,ExactWest.ok70⟩
  | 71 => ⟨_,ExactPrime.ok48⟩
  | 72 => ⟨_,ok72⟩
  | 73 => ⟨_,ok73⟩
  | 74 => ⟨_,ExactPrime.ok49⟩
  | 75 => ⟨_,ExactWest.ok73⟩
  | 76 => ⟨_,ok76⟩
  | 77 => ⟨_,ok77⟩
  | 78 => ⟨_,ExactPrime.ok51⟩
  | 79 => ⟨_,ExactPrime.ok52⟩
  | 80 => ⟨_,ExactWest.ok77⟩
  | 81 => ⟨_,ExactPrime.ok53⟩
  | 82 => ⟨_,ok82⟩
  | 83 => ⟨_,ExactPrime.ok54⟩
  | 84 => ⟨_,ExactCentral.ok113⟩
  | _+85 => ⟨_,ExactPrime.ok0⟩

def records := (rowsBatch0 ++ (rowsBatch1 ++ (rowsBatch2 ++ (rowsBatch3 ++ []))))
theorem paid : Lite.All bank records := (Lite.append completed0 (Lite.append completed1 (Lite.append completed2 (Lite.append completed3 (show Lite.All bank [] from fun _ h => nomatch h)))))
def included := records.map Lite.key
theorem verified : Regrid.Verified included := Lite.verified (d := bank) valid paid
#print axioms verified

end
end Thomson18.Ordered.ExactMiddle
