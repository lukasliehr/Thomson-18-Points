import T18.OrderedDynamic
import T18.OrderedEastTable00
import T18.OrderedPrimeCatalog
import T18.OrderedNorthCatalog

namespace Thomson18.Ordered.ExactEast
noncomputable section
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 30000

theorem code13 : Leaf.catalogCheck speed13 (Dynamic.columns col13) = true := by decide +kernel
theorem ok13 : Leaf.ValidTable speed13 (Dynamic.line 715541752 1095925298) (Leaf.readCols (Dynamic.columns col13)) :=
  Dynamic.table code13 rows13

theorem code19 : Leaf.catalogCheck speed19 (Dynamic.columns col19) = true := by decide +kernel
theorem ok19 : Leaf.ValidTable speed19 (Dynamic.line 1109117880 1122497217) (Leaf.readCols (Dynamic.columns col19)) :=
  Dynamic.table code19 rows19

theorem code23 : Leaf.catalogCheck speed23 (Dynamic.columns col23) = true := by decide +kernel
theorem ok23 : Leaf.ValidTable speed23 (Dynamic.line 1140175425 1371130921) (Leaf.readCols (Dynamic.columns col23)) :=
  Dynamic.table code23 rows23

theorem code35 : Leaf.catalogCheck speed35 (Dynamic.columns col35) = true := by decide +kernel
theorem ok35 : Leaf.ValidTable speed35 (Dynamic.line 1294088074 1728196732) (Leaf.readCols (Dynamic.columns col35)) :=
  Dynamic.table code35 rows35

theorem code39 : Leaf.catalogCheck speed39 (Dynamic.columns col39) = true := by decide +kernel
theorem ok39 : Leaf.ValidTable speed39 (Dynamic.line 1344180362 1766018361) (Leaf.readCols (Dynamic.columns col39)) :=
  Dynamic.table code39 rows39

theorem code46 : Leaf.catalogCheck speed46 (Dynamic.columns col46) = true := by decide +kernel
theorem ok46 : Leaf.ValidTable speed46 (Dynamic.line 1613162836 1987534739) (Leaf.readCols (Dynamic.columns col46)) :=
  Dynamic.table code46 rows46

theorem code48 : Leaf.catalogCheck speed48 (Dynamic.columns col48) = true := by decide +kernel
theorem ok48 : Leaf.ValidTable speed48 (Dynamic.line 1651196822 1666868605) (Leaf.readCols (Dynamic.columns col48)) :=
  Dynamic.table code48 rows48

theorem code49 : Leaf.catalogCheck speed49 (Dynamic.columns col49) = true := by decide +kernel
theorem ok49 : Leaf.ValidTable speed49 (Dynamic.line 1651196822 2000000001) (Leaf.readCols (Dynamic.columns col49)) :=
  Dynamic.table code49 rows49

theorem code53 : Leaf.catalogCheck speed53 (Dynamic.columns col53) = true := by decide +kernel
theorem ok53 : Leaf.ValidTable speed53 (Dynamic.line 1795892230 1985252857) (Leaf.readCols (Dynamic.columns col53)) :=
  Dynamic.table code53 rows53

theorem code56 : Leaf.catalogCheck speed56 (Dynamic.columns col56) = true := by decide +kernel
theorem ok56 : Leaf.ValidTable speed56 (Dynamic.line 1807547759 1816590213) (Leaf.readCols (Dynamic.columns col56)) :=
  Dynamic.table code56 rows56

theorem code63 : Leaf.catalogCheck speed63 (Dynamic.columns col63) = true := by decide +kernel
theorem ok63 : Leaf.ValidTable speed63 (Dynamic.line 1844585806 2000000001) (Leaf.readCols (Dynamic.columns col63)) :=
  Dynamic.table code63 rows63

def cat : Nat → Nat → Nat
  | 0 => ExactPrime.speed0
  | 1 => ExactPrime.speed1
  | 2 => ExactPrime.speed2
  | 3 => ExactPrime.speed3
  | 4 => ExactPrime.speed4
  | 5 => ExactPrime.speed5
  | 6 => ExactPrime.speed6
  | 7 => ExactPrime.speed7
  | 8 => ExactPrime.speed8
  | 9 => ExactPrime.speed9
  | 10 => ExactPrime.speed10
  | 11 => ExactPrime.speed11
  | 12 => ExactPrime.speed12
  | 13 => speed13
  | 14 => ExactPrime.speed13
  | 15 => ExactPrime.speed14
  | 16 => ExactPrime.speed15
  | 17 => ExactNorth.speed19
  | 18 => ExactPrime.speed16
  | 19 => speed19
  | 20 => ExactPrime.speed17
  | 21 => ExactNorth.speed21
  | 22 => ExactPrime.speed18
  | 23 => speed23
  | 24 => ExactNorth.speed23
  | 25 => ExactPrime.speed19
  | 26 => ExactPrime.speed20
  | 27 => ExactPrime.speed21
  | 28 => ExactPrime.speed22
  | 29 => ExactPrime.speed23
  | 30 => ExactPrime.speed24
  | 31 => ExactPrime.speed25
  | 32 => ExactPrime.speed26
  | 33 => ExactPrime.speed27
  | 34 => ExactPrime.speed28
  | 35 => speed35
  | 36 => ExactPrime.speed29
  | 37 => ExactPrime.speed31
  | 38 => ExactPrime.speed32
  | 39 => speed39
  | 40 => ExactPrime.speed33
  | 41 => ExactPrime.speed34
  | 42 => ExactPrime.speed35
  | 43 => ExactPrime.speed36
  | 44 => ExactPrime.speed37
  | 45 => ExactPrime.speed38
  | 46 => speed46
  | 47 => ExactPrime.speed39
  | 48 => speed48
  | 49 => speed49
  | 50 => ExactPrime.speed40
  | 51 => ExactPrime.speed41
  | 52 => ExactPrime.speed42
  | 53 => speed53
  | 54 => ExactNorth.speed55
  | 55 => ExactNorth.speed56
  | 56 => speed56
  | 57 => ExactNorth.speed58
  | 58 => ExactPrime.speed44
  | 59 => ExactPrime.speed45
  | 60 => ExactPrime.speed46
  | 61 => ExactPrime.speed47
  | 62 => ExactPrime.speed48
  | 63 => speed63
  | 64 => ExactPrime.speed49
  | 65 => ExactPrime.speed50
  | 66 => ExactPrime.speed51
  | 67 => ExactPrime.speed52
  | 68 => ExactPrime.speed53
  | 69 => ExactPrime.speed54
  | _ => ExactPrime.speed0

def knots : Nat → Nat → ℤ
  | 0 => Dynamic.line 715541752 953784915
  | 1 => Dynamic.line 715541752 978624374
  | 2 => Dynamic.line 715541752 981786702
  | 3 => Dynamic.line 715541752 993505037
  | 4 => Dynamic.line 715541752 999852822
  | 5 => Dynamic.line 715541752 1024648783
  | 6 => Dynamic.line 715541752 1029516940
  | 7 => Dynamic.line 715541752 1044098881
  | 8 => Dynamic.line 715541752 1048808849
  | 9 => Dynamic.line 715541752 1066726361
  | 10 => Dynamic.line 715541752 1069535006
  | 11 => Dynamic.line 715541752 1073802710
  | 12 => Dynamic.line 715541752 1080301930
  | 13 => Dynamic.line 715541752 1095925298
  | 14 => Dynamic.line 715541752 1122497217
  | 15 => Dynamic.line 755077792 1109117881
  | 16 => Dynamic.line 755077792 1122497217
  | 17 => Dynamic.line 886103352 1122497217
  | 18 => Dynamic.line 948683298 1122497217
  | 19 => Dynamic.line 1109117880 1122497217
  | 20 => Dynamic.line 1122497216 1326649917
  | 21 => Dynamic.line 1122497216 1359541321
  | 22 => Dynamic.line 1122497216 1480938606
  | 23 => Dynamic.line 1140175425 1371130921
  | 24 => Dynamic.line 1140175425 1405828085
  | 25 => Dynamic.line 1140175425 1480938606
  | 26 => Dynamic.line 1140175425 1514324653
  | 27 => Dynamic.line 1140175425 1586583877
  | 28 => Dynamic.line 1147714423 1586583877
  | 29 => Dynamic.line 1209159168 1655918445
  | 30 => Dynamic.line 1241799458 1655918445
  | 31 => Dynamic.line 1241799458 1685842785
  | 32 => Dynamic.line 1255669225 1666344864
  | 33 => Dynamic.line 1294088074 1695483396
  | 34 => Dynamic.line 1294088074 1713086088
  | 35 => Dynamic.line 1294088074 1728196732
  | 36 => Dynamic.line 1314085555 1734018699
  | 37 => Dynamic.line 1344180362 1734018699
  | 38 => Dynamic.line 1344180362 1756935073
  | 39 => Dynamic.line 1344180362 1766018361
  | 40 => Dynamic.line 1430652642 1829417116
  | 41 => Dynamic.line 1465184965 1829417116
  | 42 => Dynamic.line 1536229149 1829417116
  | 43 => Dynamic.line 1536229149 1856547060
  | 44 => Dynamic.line 1536229149 1869964434
  | 45 => Dynamic.line 1565980311 1858063509
  | 46 => Dynamic.line 1613162836 1987534739
  | 47 => Dynamic.line 1627972461 1987534739
  | 48 => Dynamic.line 1651196822 1666868605
  | 49 => Dynamic.line 1651196822 2000000001
  | 50 => Dynamic.line 1658401138 1987534739
  | 51 => Dynamic.line 1666868604 2000000001
  | 52 => Dynamic.line 1684770294 2000000001
  | 53 => Dynamic.line 1795892230 1985252857
  | 54 => Dynamic.line 1800341329 1985252857
  | 55 => Dynamic.line 1802549698 1994789567
  | 56 => Dynamic.line 1807547759 1816590213
  | 57 => Dynamic.line 1810299813 1994789567
  | 58 => Dynamic.line 1816590212 1985252857
  | 59 => Dynamic.line 1823521018 1985252857
  | 60 => Dynamic.line 1825713258 1985252857
  | 61 => Dynamic.line 1827566688 1994789567
  | 62 => Dynamic.line 1833353598 1994789567
  | 63 => Dynamic.line 1844585806 2000000001
  | 64 => Dynamic.line 1849656428 1985252857
  | 65 => Dynamic.line 1849656428 2000000001
  | 66 => Dynamic.line 1858627665 2000000001
  | 67 => Dynamic.line 1859888549 1994789567
  | 68 => Dynamic.line 1877364322 2000000001
  | 69 => Dynamic.line 1907878402 2000000001
  | _ => Dynamic.line 715541752 953784915

theorem valid : ∀ k, ∃ B, Leaf.ValidTable (cat k) (knots k) B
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
  | 13 => ⟨_,ok13⟩
  | 14 => ⟨_,ExactPrime.ok13⟩
  | 15 => ⟨_,ExactPrime.ok14⟩
  | 16 => ⟨_,ExactPrime.ok15⟩
  | 17 => ⟨_,ExactNorth.ok19⟩
  | 18 => ⟨_,ExactPrime.ok16⟩
  | 19 => ⟨_,ok19⟩
  | 20 => ⟨_,ExactPrime.ok17⟩
  | 21 => ⟨_,ExactNorth.ok21⟩
  | 22 => ⟨_,ExactPrime.ok18⟩
  | 23 => ⟨_,ok23⟩
  | 24 => ⟨_,ExactNorth.ok23⟩
  | 25 => ⟨_,ExactPrime.ok19⟩
  | 26 => ⟨_,ExactPrime.ok20⟩
  | 27 => ⟨_,ExactPrime.ok21⟩
  | 28 => ⟨_,ExactPrime.ok22⟩
  | 29 => ⟨_,ExactPrime.ok23⟩
  | 30 => ⟨_,ExactPrime.ok24⟩
  | 31 => ⟨_,ExactPrime.ok25⟩
  | 32 => ⟨_,ExactPrime.ok26⟩
  | 33 => ⟨_,ExactPrime.ok27⟩
  | 34 => ⟨_,ExactPrime.ok28⟩
  | 35 => ⟨_,ok35⟩
  | 36 => ⟨_,ExactPrime.ok29⟩
  | 37 => ⟨_,ExactPrime.ok31⟩
  | 38 => ⟨_,ExactPrime.ok32⟩
  | 39 => ⟨_,ok39⟩
  | 40 => ⟨_,ExactPrime.ok33⟩
  | 41 => ⟨_,ExactPrime.ok34⟩
  | 42 => ⟨_,ExactPrime.ok35⟩
  | 43 => ⟨_,ExactPrime.ok36⟩
  | 44 => ⟨_,ExactPrime.ok37⟩
  | 45 => ⟨_,ExactPrime.ok38⟩
  | 46 => ⟨_,ok46⟩
  | 47 => ⟨_,ExactPrime.ok39⟩
  | 48 => ⟨_,ok48⟩
  | 49 => ⟨_,ok49⟩
  | 50 => ⟨_,ExactPrime.ok40⟩
  | 51 => ⟨_,ExactPrime.ok41⟩
  | 52 => ⟨_,ExactPrime.ok42⟩
  | 53 => ⟨_,ok53⟩
  | 54 => ⟨_,ExactNorth.ok55⟩
  | 55 => ⟨_,ExactNorth.ok56⟩
  | 56 => ⟨_,ok56⟩
  | 57 => ⟨_,ExactNorth.ok58⟩
  | 58 => ⟨_,ExactPrime.ok44⟩
  | 59 => ⟨_,ExactPrime.ok45⟩
  | 60 => ⟨_,ExactPrime.ok46⟩
  | 61 => ⟨_,ExactPrime.ok47⟩
  | 62 => ⟨_,ExactPrime.ok48⟩
  | 63 => ⟨_,ok63⟩
  | 64 => ⟨_,ExactPrime.ok49⟩
  | 65 => ⟨_,ExactPrime.ok50⟩
  | 66 => ⟨_,ExactPrime.ok51⟩
  | 67 => ⟨_,ExactPrime.ok52⟩
  | 68 => ⟨_,ExactPrime.ok53⟩
  | 69 => ⟨_,ExactPrime.ok54⟩
  | _+70 => ⟨_,ExactPrime.ok0⟩

def catalog : Dynamic.Catalog := ⟨cat, knots, valid⟩

end
end Thomson18.Ordered.ExactEast
