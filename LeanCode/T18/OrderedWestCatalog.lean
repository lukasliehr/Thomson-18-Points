import T18.OrderedDynamic
import T18.OrderedWestTable01
import T18.OrderedPrimeCatalog
import T18.OrderedNorthCatalog
import T18.OrderedEastCatalog

namespace Thomson18.Ordered.ExactWest
noncomputable section
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 30000

theorem code3 : Leaf.catalogCheck speed3 (Dynamic.columns col3) = true := by decide +kernel
theorem ok3 : Leaf.ValidTable speed3 (Dynamic.line 715541752 989800821) (Leaf.readCols (Dynamic.columns col3)) :=
  Dynamic.table code3 rows3

theorem code10 : Leaf.catalogCheck speed10 (Dynamic.columns col10) = true := by decide +kernel
theorem ok10 : Leaf.ValidTable speed10 (Dynamic.line 715541752 1050668896) (Leaf.readCols (Dynamic.columns col10)) :=
  Dynamic.table code10 rows10

theorem code11 : Leaf.catalogCheck speed11 (Dynamic.columns col11) = true := by decide +kernel
theorem ok11 : Leaf.ValidTable speed11 (Dynamic.line 715541752 1061627175) (Leaf.readCols (Dynamic.columns col11)) :=
  Dynamic.table code11 rows11

theorem code17 : Leaf.catalogCheck speed17 (Dynamic.columns col17) = true := by decide +kernel
theorem ok17 : Leaf.ValidTable speed17 (Dynamic.line 728108832 1044098881) (Leaf.readCols (Dynamic.columns col17)) :=
  Dynamic.table code17 rows17

theorem code24 : Leaf.catalogCheck speed24 (Dynamic.columns col24) = true := by decide +kernel
theorem ok24 : Leaf.ValidTable speed24 (Dynamic.line 1140175425 1326649917) (Leaf.readCols (Dynamic.columns col24)) :=
  Dynamic.table code24 rows24

theorem code27 : Leaf.catalogCheck speed27 (Dynamic.columns col27) = true := by decide +kernel
theorem ok27 : Leaf.ValidTable speed27 (Dynamic.line 1140175425 1494382533) (Leaf.readCols (Dynamic.columns col27)) :=
  Dynamic.table code27 rows27

theorem code32 : Leaf.catalogCheck speed32 (Dynamic.columns col32) = true := by decide +kernel
theorem ok32 : Leaf.ValidTable speed32 (Dynamic.line 1225587978 1655918445) (Leaf.readCols (Dynamic.columns col32)) :=
  Dynamic.table code32 rows32

theorem code34 : Leaf.catalogCheck speed34 (Dynamic.columns col34) = true := by decide +kernel
theorem ok34 : Leaf.ValidTable speed34 (Dynamic.line 1241799458 1667952606) (Leaf.readCols (Dynamic.columns col34)) :=
  Dynamic.table code34 rows34

theorem code38 : Leaf.catalogCheck speed38 (Dynamic.columns col38) = true := by decide +kernel
theorem ok38 : Leaf.ValidTable speed38 (Dynamic.line 1294088074 1707238690) (Leaf.readCols (Dynamic.columns col38)) :=
  Dynamic.table code38 rows38

theorem code41 : Leaf.catalogCheck speed41 (Dynamic.columns col41) = true := by decide +kernel
theorem ok41 : Leaf.ValidTable speed41 (Dynamic.line 1329218134 1734018699) (Leaf.readCols (Dynamic.columns col41)) :=
  Dynamic.table code41 rows41

theorem code43 : Leaf.catalogCheck speed43 (Dynamic.columns col43) = true := by decide +kernel
theorem ok43 : Leaf.ValidTable speed43 (Dynamic.line 1344180362 1745514494) (Leaf.readCols (Dynamic.columns col43)) :=
  Dynamic.table code43 rows43

theorem code46 : Leaf.catalogCheck speed46 (Dynamic.columns col46) = true := by decide +kernel
theorem ok46 : Leaf.ValidTable speed46 (Dynamic.line 1451470628 1829417116) (Leaf.readCols (Dynamic.columns col46)) :=
  Dynamic.table code46 rows46

theorem code49 : Leaf.catalogCheck speed49 (Dynamic.columns col49) = true := by decide +kernel
theorem ok49 : Leaf.ValidTable speed49 (Dynamic.line 1536229149 1840317088) (Leaf.readCols (Dynamic.columns col49)) :=
  Dynamic.table code49 rows49

theorem code56 : Leaf.catalogCheck speed56 (Dynamic.columns col56) = true := by decide +kernel
theorem ok56 : Leaf.ValidTable speed56 (Dynamic.line 1672857120 2000000001) (Leaf.readCols (Dynamic.columns col56)) :=
  Dynamic.table code56 rows56

theorem code58 : Leaf.catalogCheck speed58 (Dynamic.columns col58) = true := by decide +kernel
theorem ok58 : Leaf.ValidTable speed58 (Dynamic.line 1800341329 1807547760) (Leaf.readCols (Dynamic.columns col58)) :=
  Dynamic.table code58 rows58

theorem code61 : Leaf.catalogCheck speed61 (Dynamic.columns col61) = true := by decide +kernel
theorem ok61 : Leaf.ValidTable speed61 (Dynamic.line 1810299813 1827566689) (Leaf.readCols (Dynamic.columns col61)) :=
  Dynamic.table code61 rows61

theorem code65 : Leaf.catalogCheck speed65 (Dynamic.columns col65) = true := by decide +kernel
theorem ok65 : Leaf.ValidTable speed65 (Dynamic.line 1822423908 1985252857) (Leaf.readCols (Dynamic.columns col65)) :=
  Dynamic.table code65 rows65

theorem code68 : Leaf.catalogCheck speed68 (Dynamic.columns col68) = true := by decide +kernel
theorem ok68 : Leaf.ValidTable speed68 (Dynamic.line 1827566688 1832808069) (Leaf.readCols (Dynamic.columns col68)) :=
  Dynamic.table code68 rows68

theorem code70 : Leaf.catalogCheck speed70 (Dynamic.columns col70) = true := by decide +kernel
theorem ok70 : Leaf.ValidTable speed70 (Dynamic.line 1832808068 1994789567) (Leaf.readCols (Dynamic.columns col70)) :=
  Dynamic.table code70 rows70

theorem code73 : Leaf.catalogCheck speed73 (Dynamic.columns col73) = true := by decide +kernel
theorem ok73 : Leaf.ValidTable speed73 (Dynamic.line 1849656428 1995301708) (Leaf.readCols (Dynamic.columns col73)) :=
  Dynamic.table code73 rows73

theorem code77 : Leaf.catalogCheck speed77 (Dynamic.columns col77) = true := by decide +kernel
theorem ok77 : Leaf.ValidTable speed77 (Dynamic.line 1869357322 2000000001) (Leaf.readCols (Dynamic.columns col77)) :=
  Dynamic.table code77 rows77

def cat : Nat → Nat → Nat
  | 0 => ExactPrime.speed0
  | 1 => ExactPrime.speed1
  | 2 => ExactPrime.speed2
  | 3 => speed3
  | 4 => ExactPrime.speed3
  | 5 => ExactPrime.speed4
  | 6 => ExactPrime.speed5
  | 7 => ExactPrime.speed6
  | 8 => ExactPrime.speed7
  | 9 => ExactPrime.speed8
  | 10 => speed10
  | 11 => speed11
  | 12 => ExactPrime.speed9
  | 13 => ExactPrime.speed10
  | 14 => ExactPrime.speed11
  | 15 => ExactPrime.speed12
  | 16 => ExactPrime.speed13
  | 17 => speed17
  | 18 => ExactPrime.speed14
  | 19 => ExactPrime.speed15
  | 20 => ExactPrime.speed16
  | 21 => ExactPrime.speed17
  | 22 => ExactNorth.speed20
  | 23 => ExactPrime.speed18
  | 24 => speed24
  | 25 => ExactEast.speed23
  | 26 => ExactPrime.speed19
  | 27 => speed27
  | 28 => ExactPrime.speed20
  | 29 => ExactPrime.speed21
  | 30 => ExactPrime.speed22
  | 31 => ExactPrime.speed23
  | 32 => speed32
  | 33 => ExactPrime.speed24
  | 34 => speed34
  | 35 => ExactPrime.speed25
  | 36 => ExactPrime.speed26
  | 37 => ExactPrime.speed27
  | 38 => speed38
  | 39 => ExactPrime.speed28
  | 40 => ExactPrime.speed29
  | 41 => speed41
  | 42 => ExactPrime.speed31
  | 43 => speed43
  | 44 => ExactPrime.speed32
  | 45 => ExactPrime.speed33
  | 46 => speed46
  | 47 => ExactPrime.speed34
  | 48 => ExactPrime.speed35
  | 49 => speed49
  | 50 => ExactPrime.speed36
  | 51 => ExactPrime.speed37
  | 52 => ExactPrime.speed38
  | 53 => ExactPrime.speed39
  | 54 => ExactPrime.speed40
  | 55 => ExactPrime.speed41
  | 56 => speed56
  | 57 => ExactPrime.speed42
  | 58 => speed58
  | 59 => ExactNorth.speed55
  | 60 => ExactPrime.speed43
  | 61 => speed61
  | 62 => ExactNorth.speed58
  | 63 => ExactPrime.speed44
  | 64 => ExactNorth.speed59
  | 65 => speed65
  | 66 => ExactPrime.speed45
  | 67 => ExactPrime.speed46
  | 68 => speed68
  | 69 => ExactPrime.speed47
  | 70 => speed70
  | 71 => ExactPrime.speed48
  | 72 => ExactPrime.speed49
  | 73 => speed73
  | 74 => ExactPrime.speed50
  | 75 => ExactPrime.speed51
  | 76 => ExactPrime.speed52
  | 77 => speed77
  | 78 => ExactPrime.speed53
  | 79 => ExactPrime.speed54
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
  | 21 => Dynamic.line 1122497216 1326649917
  | 22 => Dynamic.line 1122497216 1342517264
  | 23 => Dynamic.line 1122497216 1480938606
  | 24 => Dynamic.line 1140175425 1326649917
  | 25 => Dynamic.line 1140175425 1371130921
  | 26 => Dynamic.line 1140175425 1480938606
  | 27 => Dynamic.line 1140175425 1494382533
  | 28 => Dynamic.line 1140175425 1514324653
  | 29 => Dynamic.line 1140175425 1586583877
  | 30 => Dynamic.line 1147714423 1586583877
  | 31 => Dynamic.line 1209159168 1655918445
  | 32 => Dynamic.line 1225587978 1655918445
  | 33 => Dynamic.line 1241799458 1655918445
  | 34 => Dynamic.line 1241799458 1667952606
  | 35 => Dynamic.line 1241799458 1685842785
  | 36 => Dynamic.line 1255669225 1666344864
  | 37 => Dynamic.line 1294088074 1695483396
  | 38 => Dynamic.line 1294088074 1707238690
  | 39 => Dynamic.line 1294088074 1713086088
  | 40 => Dynamic.line 1314085555 1734018699
  | 41 => Dynamic.line 1329218134 1734018699
  | 42 => Dynamic.line 1344180362 1734018699
  | 43 => Dynamic.line 1344180362 1745514494
  | 44 => Dynamic.line 1344180362 1756935073
  | 45 => Dynamic.line 1430652642 1829417116
  | 46 => Dynamic.line 1451470628 1829417116
  | 47 => Dynamic.line 1465184965 1829417116
  | 48 => Dynamic.line 1536229149 1829417116
  | 49 => Dynamic.line 1536229149 1840317088
  | 50 => Dynamic.line 1536229149 1856547060
  | 51 => Dynamic.line 1536229149 1869964434
  | 52 => Dynamic.line 1565980311 1858063509
  | 53 => Dynamic.line 1627972461 1987534739
  | 54 => Dynamic.line 1658401138 1987534739
  | 55 => Dynamic.line 1666868604 2000000001
  | 56 => Dynamic.line 1672857120 2000000001
  | 57 => Dynamic.line 1684770294 2000000001
  | 58 => Dynamic.line 1800341329 1807547760
  | 59 => Dynamic.line 1800341329 1985252857
  | 60 => Dynamic.line 1807547759 1985252857
  | 61 => Dynamic.line 1810299813 1827566689
  | 62 => Dynamic.line 1810299813 1994789567
  | 63 => Dynamic.line 1816590212 1985252857
  | 64 => Dynamic.line 1817466757 1994789567
  | 65 => Dynamic.line 1822423908 1985252857
  | 66 => Dynamic.line 1823521018 1985252857
  | 67 => Dynamic.line 1825713258 1985252857
  | 68 => Dynamic.line 1827566688 1832808069
  | 69 => Dynamic.line 1827566688 1994789567
  | 70 => Dynamic.line 1832808068 1994789567
  | 71 => Dynamic.line 1833353598 1994789567
  | 72 => Dynamic.line 1849656428 1985252857
  | 73 => Dynamic.line 1849656428 1995301708
  | 74 => Dynamic.line 1849656428 2000000001
  | 75 => Dynamic.line 1858627665 2000000001
  | 76 => Dynamic.line 1859888549 1994789567
  | 77 => Dynamic.line 1869357322 2000000001
  | 78 => Dynamic.line 1877364322 2000000001
  | 79 => Dynamic.line 1907878402 2000000001
  | _ => Dynamic.line 715541752 953784915

theorem valid : ∀ k, ∃ B, Leaf.ValidTable (cat k) (knots k) B
  | 0 => ⟨_,ExactPrime.ok0⟩
  | 1 => ⟨_,ExactPrime.ok1⟩
  | 2 => ⟨_,ExactPrime.ok2⟩
  | 3 => ⟨_,ok3⟩
  | 4 => ⟨_,ExactPrime.ok3⟩
  | 5 => ⟨_,ExactPrime.ok4⟩
  | 6 => ⟨_,ExactPrime.ok5⟩
  | 7 => ⟨_,ExactPrime.ok6⟩
  | 8 => ⟨_,ExactPrime.ok7⟩
  | 9 => ⟨_,ExactPrime.ok8⟩
  | 10 => ⟨_,ok10⟩
  | 11 => ⟨_,ok11⟩
  | 12 => ⟨_,ExactPrime.ok9⟩
  | 13 => ⟨_,ExactPrime.ok10⟩
  | 14 => ⟨_,ExactPrime.ok11⟩
  | 15 => ⟨_,ExactPrime.ok12⟩
  | 16 => ⟨_,ExactPrime.ok13⟩
  | 17 => ⟨_,ok17⟩
  | 18 => ⟨_,ExactPrime.ok14⟩
  | 19 => ⟨_,ExactPrime.ok15⟩
  | 20 => ⟨_,ExactPrime.ok16⟩
  | 21 => ⟨_,ExactPrime.ok17⟩
  | 22 => ⟨_,ExactNorth.ok20⟩
  | 23 => ⟨_,ExactPrime.ok18⟩
  | 24 => ⟨_,ok24⟩
  | 25 => ⟨_,ExactEast.ok23⟩
  | 26 => ⟨_,ExactPrime.ok19⟩
  | 27 => ⟨_,ok27⟩
  | 28 => ⟨_,ExactPrime.ok20⟩
  | 29 => ⟨_,ExactPrime.ok21⟩
  | 30 => ⟨_,ExactPrime.ok22⟩
  | 31 => ⟨_,ExactPrime.ok23⟩
  | 32 => ⟨_,ok32⟩
  | 33 => ⟨_,ExactPrime.ok24⟩
  | 34 => ⟨_,ok34⟩
  | 35 => ⟨_,ExactPrime.ok25⟩
  | 36 => ⟨_,ExactPrime.ok26⟩
  | 37 => ⟨_,ExactPrime.ok27⟩
  | 38 => ⟨_,ok38⟩
  | 39 => ⟨_,ExactPrime.ok28⟩
  | 40 => ⟨_,ExactPrime.ok29⟩
  | 41 => ⟨_,ok41⟩
  | 42 => ⟨_,ExactPrime.ok31⟩
  | 43 => ⟨_,ok43⟩
  | 44 => ⟨_,ExactPrime.ok32⟩
  | 45 => ⟨_,ExactPrime.ok33⟩
  | 46 => ⟨_,ok46⟩
  | 47 => ⟨_,ExactPrime.ok34⟩
  | 48 => ⟨_,ExactPrime.ok35⟩
  | 49 => ⟨_,ok49⟩
  | 50 => ⟨_,ExactPrime.ok36⟩
  | 51 => ⟨_,ExactPrime.ok37⟩
  | 52 => ⟨_,ExactPrime.ok38⟩
  | 53 => ⟨_,ExactPrime.ok39⟩
  | 54 => ⟨_,ExactPrime.ok40⟩
  | 55 => ⟨_,ExactPrime.ok41⟩
  | 56 => ⟨_,ok56⟩
  | 57 => ⟨_,ExactPrime.ok42⟩
  | 58 => ⟨_,ok58⟩
  | 59 => ⟨_,ExactNorth.ok55⟩
  | 60 => ⟨_,ExactPrime.ok43⟩
  | 61 => ⟨_,ok61⟩
  | 62 => ⟨_,ExactNorth.ok58⟩
  | 63 => ⟨_,ExactPrime.ok44⟩
  | 64 => ⟨_,ExactNorth.ok59⟩
  | 65 => ⟨_,ok65⟩
  | 66 => ⟨_,ExactPrime.ok45⟩
  | 67 => ⟨_,ExactPrime.ok46⟩
  | 68 => ⟨_,ok68⟩
  | 69 => ⟨_,ExactPrime.ok47⟩
  | 70 => ⟨_,ok70⟩
  | 71 => ⟨_,ExactPrime.ok48⟩
  | 72 => ⟨_,ExactPrime.ok49⟩
  | 73 => ⟨_,ok73⟩
  | 74 => ⟨_,ExactPrime.ok50⟩
  | 75 => ⟨_,ExactPrime.ok51⟩
  | 76 => ⟨_,ExactPrime.ok52⟩
  | 77 => ⟨_,ok77⟩
  | 78 => ⟨_,ExactPrime.ok53⟩
  | 79 => ⟨_,ExactPrime.ok54⟩
  | _+80 => ⟨_,ExactPrime.ok0⟩

def catalog : Dynamic.Catalog := ⟨cat, knots, valid⟩

end
end Thomson18.Ordered.ExactWest
