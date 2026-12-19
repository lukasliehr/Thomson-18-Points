import T18.OrderedDynamic
import T18.OrderedLateTable00
import T18.OrderedPrimeCatalog
import T18.OrderedNorthCatalog
import T18.OrderedEastCatalog
import T18.OrderedWestCatalog
import T18.OrderedUpperCatalog
import T18.OrderedCentralCatalog

namespace Thomson18.Ordered.ExactLate
noncomputable section
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 30000

theorem code21 : Leaf.catalogCheck speed21 (Dynamic.columns col21) = true := by decide +kernel
theorem ok21 : Leaf.ValidTable speed21 (Dynamic.line 1061627174 1080301930) (Leaf.readCols (Dynamic.columns col21)) :=
  Dynamic.table code21 rows21

theorem code55 : Leaf.catalogCheck speed55 (Dynamic.columns col55) = true := by decide +kernel
theorem ok55 : Leaf.ValidTable speed55 (Dynamic.line 1666868604 1672857121) (Leaf.readCols (Dynamic.columns col55)) :=
  Dynamic.table code55 rows55

theorem code59 : Leaf.catalogCheck speed59 (Dynamic.columns col59) = true := by decide +kernel
theorem ok59 : Leaf.ValidTable speed59 (Dynamic.line 1745514493 1756935073) (Leaf.readCols (Dynamic.columns col59)) :=
  Dynamic.table code59 rows59

theorem code65 : Leaf.catalogCheck speed65 (Dynamic.columns col65) = true := by decide +kernel
theorem ok65 : Leaf.ValidTable speed65 (Dynamic.line 1816590212 1822423909) (Leaf.readCols (Dynamic.columns col65)) :=
  Dynamic.table code65 rows65

def cat : Nat → Nat → Nat
  | 0 => ExactPrime.speed0
  | 1 => ExactPrime.speed1
  | 2 => ExactPrime.speed2
  | 3 => ExactWest.speed3
  | 4 => ExactPrime.speed3
  | 5 => ExactPrime.speed4
  | 6 => ExactPrime.speed5
  | 7 => ExactPrime.speed6
  | 8 => ExactPrime.speed7
  | 9 => ExactPrime.speed8
  | 10 => ExactWest.speed10
  | 11 => ExactWest.speed11
  | 12 => ExactPrime.speed9
  | 13 => ExactPrime.speed10
  | 14 => ExactPrime.speed11
  | 15 => ExactPrime.speed12
  | 16 => ExactPrime.speed13
  | 17 => ExactWest.speed17
  | 18 => ExactPrime.speed14
  | 19 => ExactPrime.speed15
  | 20 => ExactPrime.speed16
  | 21 => speed21
  | 22 => ExactPrime.speed17
  | 23 => ExactNorth.speed20
  | 24 => ExactPrime.speed18
  | 25 => ExactWest.speed24
  | 26 => ExactEast.speed23
  | 27 => ExactPrime.speed19
  | 28 => ExactWest.speed27
  | 29 => ExactPrime.speed20
  | 30 => ExactPrime.speed21
  | 31 => ExactPrime.speed22
  | 32 => ExactPrime.speed23
  | 33 => ExactWest.speed32
  | 34 => ExactPrime.speed24
  | 35 => ExactWest.speed34
  | 36 => ExactPrime.speed25
  | 37 => ExactPrime.speed26
  | 38 => ExactPrime.speed27
  | 39 => ExactWest.speed38
  | 40 => ExactPrime.speed28
  | 41 => ExactPrime.speed29
  | 42 => ExactWest.speed41
  | 43 => ExactPrime.speed31
  | 44 => ExactWest.speed43
  | 45 => ExactPrime.speed32
  | 46 => ExactPrime.speed33
  | 47 => ExactWest.speed46
  | 48 => ExactPrime.speed34
  | 49 => ExactPrime.speed35
  | 50 => ExactPrime.speed36
  | 51 => ExactPrime.speed37
  | 52 => ExactPrime.speed38
  | 53 => ExactPrime.speed39
  | 54 => ExactPrime.speed40
  | 55 => speed55
  | 56 => ExactPrime.speed41
  | 57 => ExactWest.speed56
  | 58 => ExactPrime.speed42
  | 59 => speed59
  | 60 => ExactNorth.speed55
  | 61 => ExactEast.speed56
  | 62 => ExactPrime.speed43
  | 63 => ExactWest.speed61
  | 64 => ExactNorth.speed58
  | 65 => speed65
  | 66 => ExactPrime.speed44
  | 67 => ExactNorth.speed59
  | 68 => ExactWest.speed65
  | 69 => ExactPrime.speed45
  | 70 => ExactPrime.speed46
  | 71 => ExactWest.speed68
  | 72 => ExactPrime.speed47
  | 73 => ExactWest.speed70
  | 74 => ExactPrime.speed48
  | 75 => ExactPrime.speed49
  | 76 => ExactWest.speed73
  | 77 => ExactPrime.speed50
  | 78 => ExactPrime.speed51
  | 79 => ExactPrime.speed52
  | 80 => ExactWest.speed77
  | 81 => ExactPrime.speed53
  | 82 => ExactPrime.speed54
  | _ => ExactPrime.speed0

def knots : Nat → Nat → ℤ
  | 0 => Dynamic.line 715541752 953784915
  | 1 => Dynamic.line 715541752 978624374
  | 2 => Dynamic.line 715541752 981786702
  | 3 => Dynamic.line 715541752 989800821
  | 4 => Dynamic.line 715541752 993505037
  | 5 => Dynamic.line 715541752 999852822
  | 6 => Dynamic.line 715541752 1024648783
  | 7 => Dynamic.line 715541752 1029516940
  | 8 => Dynamic.line 715541752 1044098881
  | 9 => Dynamic.line 715541752 1048808849
  | 10 => Dynamic.line 715541752 1050668896
  | 11 => Dynamic.line 715541752 1061627175
  | 12 => Dynamic.line 715541752 1066726361
  | 13 => Dynamic.line 715541752 1069535006
  | 14 => Dynamic.line 715541752 1073802710
  | 15 => Dynamic.line 715541752 1080301930
  | 16 => Dynamic.line 715541752 1122497217
  | 17 => Dynamic.line 728108832 1044098881
  | 18 => Dynamic.line 755077792 1109117881
  | 19 => Dynamic.line 755077792 1122497217
  | 20 => Dynamic.line 948683298 1122497217
  | 21 => Dynamic.line 1061627174 1080301930
  | 22 => Dynamic.line 1122497216 1326649917
  | 23 => Dynamic.line 1122497216 1342517264
  | 24 => Dynamic.line 1122497216 1480938606
  | 25 => Dynamic.line 1140175425 1326649917
  | 26 => Dynamic.line 1140175425 1371130921
  | 27 => Dynamic.line 1140175425 1480938606
  | 28 => Dynamic.line 1140175425 1494382533
  | 29 => Dynamic.line 1140175425 1514324653
  | 30 => Dynamic.line 1140175425 1586583877
  | 31 => Dynamic.line 1147714423 1586583877
  | 32 => Dynamic.line 1209159168 1655918445
  | 33 => Dynamic.line 1225587978 1655918445
  | 34 => Dynamic.line 1241799458 1655918445
  | 35 => Dynamic.line 1241799458 1667952606
  | 36 => Dynamic.line 1241799458 1685842785
  | 37 => Dynamic.line 1255669225 1666344864
  | 38 => Dynamic.line 1294088074 1695483396
  | 39 => Dynamic.line 1294088074 1707238690
  | 40 => Dynamic.line 1294088074 1713086088
  | 41 => Dynamic.line 1314085555 1734018699
  | 42 => Dynamic.line 1329218134 1734018699
  | 43 => Dynamic.line 1344180362 1734018699
  | 44 => Dynamic.line 1344180362 1745514494
  | 45 => Dynamic.line 1344180362 1756935073
  | 46 => Dynamic.line 1430652642 1829417116
  | 47 => Dynamic.line 1451470628 1829417116
  | 48 => Dynamic.line 1465184965 1829417116
  | 49 => Dynamic.line 1536229149 1829417116
  | 50 => Dynamic.line 1536229149 1856547060
  | 51 => Dynamic.line 1536229149 1869964434
  | 52 => Dynamic.line 1565980311 1858063509
  | 53 => Dynamic.line 1627972461 1987534739
  | 54 => Dynamic.line 1658401138 1987534739
  | 55 => Dynamic.line 1666868604 1672857121
  | 56 => Dynamic.line 1666868604 2000000001
  | 57 => Dynamic.line 1672857120 2000000001
  | 58 => Dynamic.line 1684770294 2000000001
  | 59 => Dynamic.line 1745514493 1756935073
  | 60 => Dynamic.line 1800341329 1985252857
  | 61 => Dynamic.line 1807547759 1816590213
  | 62 => Dynamic.line 1807547759 1985252857
  | 63 => Dynamic.line 1810299813 1827566689
  | 64 => Dynamic.line 1810299813 1994789567
  | 65 => Dynamic.line 1816590212 1822423909
  | 66 => Dynamic.line 1816590212 1985252857
  | 67 => Dynamic.line 1817466757 1994789567
  | 68 => Dynamic.line 1822423908 1985252857
  | 69 => Dynamic.line 1823521018 1985252857
  | 70 => Dynamic.line 1825713258 1985252857
  | 71 => Dynamic.line 1827566688 1832808069
  | 72 => Dynamic.line 1827566688 1994789567
  | 73 => Dynamic.line 1832808068 1994789567
  | 74 => Dynamic.line 1833353598 1994789567
  | 75 => Dynamic.line 1849656428 1985252857
  | 76 => Dynamic.line 1849656428 1995301708
  | 77 => Dynamic.line 1849656428 2000000001
  | 78 => Dynamic.line 1858627665 2000000001
  | 79 => Dynamic.line 1859888549 1994789567
  | 80 => Dynamic.line 1869357322 2000000001
  | 81 => Dynamic.line 1877364322 2000000001
  | 82 => Dynamic.line 1907878402 2000000001
  | _ => Dynamic.line 715541752 953784915

theorem valid : ∀ k, ∃ B, Leaf.ValidTable (cat k) (knots k) B
  | 0 => ⟨_,ExactPrime.ok0⟩
  | 1 => ⟨_,ExactPrime.ok1⟩
  | 2 => ⟨_,ExactPrime.ok2⟩
  | 3 => ⟨_,ExactWest.ok3⟩
  | 4 => ⟨_,ExactPrime.ok3⟩
  | 5 => ⟨_,ExactPrime.ok4⟩
  | 6 => ⟨_,ExactPrime.ok5⟩
  | 7 => ⟨_,ExactPrime.ok6⟩
  | 8 => ⟨_,ExactPrime.ok7⟩
  | 9 => ⟨_,ExactPrime.ok8⟩
  | 10 => ⟨_,ExactWest.ok10⟩
  | 11 => ⟨_,ExactWest.ok11⟩
  | 12 => ⟨_,ExactPrime.ok9⟩
  | 13 => ⟨_,ExactPrime.ok10⟩
  | 14 => ⟨_,ExactPrime.ok11⟩
  | 15 => ⟨_,ExactPrime.ok12⟩
  | 16 => ⟨_,ExactPrime.ok13⟩
  | 17 => ⟨_,ExactWest.ok17⟩
  | 18 => ⟨_,ExactPrime.ok14⟩
  | 19 => ⟨_,ExactPrime.ok15⟩
  | 20 => ⟨_,ExactPrime.ok16⟩
  | 21 => ⟨_,ok21⟩
  | 22 => ⟨_,ExactPrime.ok17⟩
  | 23 => ⟨_,ExactNorth.ok20⟩
  | 24 => ⟨_,ExactPrime.ok18⟩
  | 25 => ⟨_,ExactWest.ok24⟩
  | 26 => ⟨_,ExactEast.ok23⟩
  | 27 => ⟨_,ExactPrime.ok19⟩
  | 28 => ⟨_,ExactWest.ok27⟩
  | 29 => ⟨_,ExactPrime.ok20⟩
  | 30 => ⟨_,ExactPrime.ok21⟩
  | 31 => ⟨_,ExactPrime.ok22⟩
  | 32 => ⟨_,ExactPrime.ok23⟩
  | 33 => ⟨_,ExactWest.ok32⟩
  | 34 => ⟨_,ExactPrime.ok24⟩
  | 35 => ⟨_,ExactWest.ok34⟩
  | 36 => ⟨_,ExactPrime.ok25⟩
  | 37 => ⟨_,ExactPrime.ok26⟩
  | 38 => ⟨_,ExactPrime.ok27⟩
  | 39 => ⟨_,ExactWest.ok38⟩
  | 40 => ⟨_,ExactPrime.ok28⟩
  | 41 => ⟨_,ExactPrime.ok29⟩
  | 42 => ⟨_,ExactWest.ok41⟩
  | 43 => ⟨_,ExactPrime.ok31⟩
  | 44 => ⟨_,ExactWest.ok43⟩
  | 45 => ⟨_,ExactPrime.ok32⟩
  | 46 => ⟨_,ExactPrime.ok33⟩
  | 47 => ⟨_,ExactWest.ok46⟩
  | 48 => ⟨_,ExactPrime.ok34⟩
  | 49 => ⟨_,ExactPrime.ok35⟩
  | 50 => ⟨_,ExactPrime.ok36⟩
  | 51 => ⟨_,ExactPrime.ok37⟩
  | 52 => ⟨_,ExactPrime.ok38⟩
  | 53 => ⟨_,ExactPrime.ok39⟩
  | 54 => ⟨_,ExactPrime.ok40⟩
  | 55 => ⟨_,ok55⟩
  | 56 => ⟨_,ExactPrime.ok41⟩
  | 57 => ⟨_,ExactWest.ok56⟩
  | 58 => ⟨_,ExactPrime.ok42⟩
  | 59 => ⟨_,ok59⟩
  | 60 => ⟨_,ExactNorth.ok55⟩
  | 61 => ⟨_,ExactEast.ok56⟩
  | 62 => ⟨_,ExactPrime.ok43⟩
  | 63 => ⟨_,ExactWest.ok61⟩
  | 64 => ⟨_,ExactNorth.ok58⟩
  | 65 => ⟨_,ok65⟩
  | 66 => ⟨_,ExactPrime.ok44⟩
  | 67 => ⟨_,ExactNorth.ok59⟩
  | 68 => ⟨_,ExactWest.ok65⟩
  | 69 => ⟨_,ExactPrime.ok45⟩
  | 70 => ⟨_,ExactPrime.ok46⟩
  | 71 => ⟨_,ExactWest.ok68⟩
  | 72 => ⟨_,ExactPrime.ok47⟩
  | 73 => ⟨_,ExactWest.ok70⟩
  | 74 => ⟨_,ExactPrime.ok48⟩
  | 75 => ⟨_,ExactPrime.ok49⟩
  | 76 => ⟨_,ExactWest.ok73⟩
  | 77 => ⟨_,ExactPrime.ok50⟩
  | 78 => ⟨_,ExactPrime.ok51⟩
  | 79 => ⟨_,ExactPrime.ok52⟩
  | 80 => ⟨_,ExactWest.ok77⟩
  | 81 => ⟨_,ExactPrime.ok53⟩
  | 82 => ⟨_,ExactPrime.ok54⟩
  | _+83 => ⟨_,ExactPrime.ok0⟩

def catalog : Dynamic.Catalog := ⟨cat, knots, valid⟩

end
end Thomson18.Ordered.ExactLate
