import T18.OrderedDynamic
import T18.OrderedCentralTable01
import T18.OrderedPrimeCatalog
import T18.OrderedNorthCatalog
import T18.OrderedEastCatalog
import T18.OrderedWestCatalog
import T18.OrderedUpperCatalog

namespace Thomson18.Ordered.ExactCentral
noncomputable section
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 30000

theorem code8 : Leaf.catalogCheck speed8 (Dynamic.columns col8) = true := by decide +kernel
theorem ok8 : Leaf.ValidTable speed8 (Dynamic.line 715541752 1035328513) (Leaf.readCols (Dynamic.columns col8)) :=
  Dynamic.table code8 rows8

theorem code9 : Leaf.catalogCheck speed9 (Dynamic.columns col9) = true := by decide +kernel
theorem ok9 : Leaf.ValidTable speed9 (Dynamic.line 715541752 1038774402) (Leaf.readCols (Dynamic.columns col9)) :=
  Dynamic.table code9 rows9

theorem code22 : Leaf.catalogCheck speed22 (Dynamic.columns col22) = true := by decide +kernel
theorem ok22 : Leaf.ValidTable speed22 (Dynamic.line 728108832 1109117881) (Leaf.readCols (Dynamic.columns col22)) :=
  Dynamic.table code22 rows22

theorem code28 : Leaf.catalogCheck speed28 (Dynamic.columns col28) = true := by decide +kernel
theorem ok28 : Leaf.ValidTable speed28 (Dynamic.line 1080301929 1095925298) (Leaf.readCols (Dynamic.columns col28)) :=
  Dynamic.table code28 rows28

theorem code40 : Leaf.catalogCheck speed40 (Dynamic.columns col40) = true := by decide +kernel
theorem ok40 : Leaf.ValidTable speed40 (Dynamic.line 1147714423 1599139894) (Leaf.readCols (Dynamic.columns col40)) :=
  Dynamic.table code40 rows40

theorem code48 : Leaf.catalogCheck speed48 (Dynamic.columns col48) = true := by decide +kernel
theorem ok48 : Leaf.ValidTable speed48 (Dynamic.line 1278539770 1695483396) (Leaf.readCols (Dynamic.columns col48)) :=
  Dynamic.table code48 rows48

theorem code65 : Leaf.catalogCheck speed65 (Dynamic.columns col65) = true := by decide +kernel
theorem ok65 : Leaf.ValidTable speed65 (Dynamic.line 1465184965 1840317088) (Leaf.readCols (Dynamic.columns col65)) :=
  Dynamic.table code65 rows65

theorem code74 : Leaf.catalogCheck speed74 (Dynamic.columns col74) = true := by decide +kernel
theorem ok74 : Leaf.ValidTable speed74 (Dynamic.line 1613162836 1627972462) (Leaf.readCols (Dynamic.columns col74)) :=
  Dynamic.table code74 rows74

theorem code77 : Leaf.catalogCheck speed77 (Dynamic.columns col77) = true := by decide +kernel
theorem ok77 : Leaf.ValidTable speed77 (Dynamic.line 1627972461 1858063509) (Leaf.readCols (Dynamic.columns col77)) :=
  Dynamic.table code77 rows77

theorem code84 : Leaf.catalogCheck speed84 (Dynamic.columns col84) = true := by decide +kernel
theorem ok84 : Leaf.ValidTable speed84 (Dynamic.line 1713086087 1728196732) (Leaf.readCols (Dynamic.columns col84)) :=
  Dynamic.table code84 rows84

theorem code86 : Leaf.catalogCheck speed86 (Dynamic.columns col86) = true := by decide +kernel
theorem ok86 : Leaf.ValidTable speed86 (Dynamic.line 1754203210 1985252857) (Leaf.readCols (Dynamic.columns col86)) :=
  Dynamic.table code86 rows86

theorem code87 : Leaf.catalogCheck speed87 (Dynamic.columns col87) = true := by decide +kernel
theorem ok87 : Leaf.ValidTable speed87 (Dynamic.line 1756935072 1766018361) (Leaf.readCols (Dynamic.columns col87)) :=
  Dynamic.table code87 rows87

theorem code88 : Leaf.catalogCheck speed88 (Dynamic.columns col88) = true := by decide +kernel
theorem ok88 : Leaf.ValidTable speed88 (Dynamic.line 1773479321 1800341330) (Leaf.readCols (Dynamic.columns col88)) :=
  Dynamic.table code88 rows88

theorem code90 : Leaf.catalogCheck speed90 (Dynamic.columns col90) = true := by decide +kernel
theorem ok90 : Leaf.ValidTable speed90 (Dynamic.line 1795892230 1800341330) (Leaf.readCols (Dynamic.columns col90)) :=
  Dynamic.table code90 rows90

theorem code97 : Leaf.catalogCheck speed97 (Dynamic.columns col97) = true := by decide +kernel
theorem ok97 : Leaf.ValidTable speed97 (Dynamic.line 1822423908 1995301708) (Leaf.readCols (Dynamic.columns col97)) :=
  Dynamic.table code97 rows97

theorem code103 : Leaf.catalogCheck speed103 (Dynamic.columns col103) = true := by decide +kernel
theorem ok103 : Leaf.ValidTable speed103 (Dynamic.line 1844585806 1858627666) (Leaf.readCols (Dynamic.columns col103)) :=
  Dynamic.table code103 rows103

theorem code113 : Leaf.catalogCheck speed113 (Dynamic.columns col113) = true := by decide +kernel
theorem ok113 : Leaf.ValidTable speed113 (Dynamic.line 1918332609 2000000001) (Leaf.readCols (Dynamic.columns col113)) :=
  Dynamic.table code113 rows113

def cat : Nat → Nat → Nat
  | 0 => ExactPrime.speed0
  | 1 => ExactPrime.speed1
  | 2 => ExactPrime.speed2
  | 3 => ExactWest.speed3
  | 4 => ExactPrime.speed3
  | 5 => ExactPrime.speed4
  | 6 => ExactPrime.speed5
  | 7 => ExactPrime.speed6
  | 8 => speed8
  | 9 => speed9
  | 10 => ExactPrime.speed7
  | 11 => ExactPrime.speed8
  | 12 => ExactWest.speed10
  | 13 => ExactWest.speed11
  | 14 => ExactUpper.speed16
  | 15 => ExactPrime.speed9
  | 16 => ExactPrime.speed10
  | 17 => ExactPrime.speed11
  | 18 => ExactPrime.speed12
  | 19 => ExactEast.speed13
  | 20 => ExactUpper.speed23
  | 21 => ExactPrime.speed13
  | 22 => speed22
  | 23 => ExactPrime.speed14
  | 24 => ExactPrime.speed15
  | 25 => ExactNorth.speed17
  | 26 => ExactNorth.speed19
  | 27 => ExactPrime.speed16
  | 28 => speed28
  | 29 => ExactEast.speed19
  | 30 => ExactNorth.speed21
  | 31 => ExactPrime.speed18
  | 32 => ExactEast.speed23
  | 33 => ExactNorth.speed23
  | 34 => ExactNorth.speed24
  | 35 => ExactPrime.speed19
  | 36 => ExactWest.speed27
  | 37 => ExactPrime.speed20
  | 38 => ExactPrime.speed21
  | 39 => ExactPrime.speed22
  | 40 => speed40
  | 41 => ExactPrime.speed23
  | 42 => ExactWest.speed32
  | 43 => ExactPrime.speed24
  | 44 => ExactWest.speed34
  | 45 => ExactPrime.speed25
  | 46 => ExactUpper.speed50
  | 47 => ExactPrime.speed26
  | 48 => speed48
  | 49 => ExactPrime.speed27
  | 50 => ExactWest.speed38
  | 51 => ExactPrime.speed28
  | 52 => ExactEast.speed35
  | 53 => ExactUpper.speed55
  | 54 => ExactNorth.speed35
  | 55 => ExactPrime.speed29
  | 56 => ExactWest.speed41
  | 57 => ExactPrime.speed31
  | 58 => ExactWest.speed43
  | 59 => ExactPrime.speed32
  | 60 => ExactEast.speed39
  | 61 => ExactNorth.speed39
  | 62 => ExactPrime.speed33
  | 63 => ExactWest.speed46
  | 64 => ExactPrime.speed34
  | 65 => speed65
  | 66 => ExactNorth.speed43
  | 67 => ExactPrime.speed35
  | 68 => ExactPrime.speed36
  | 69 => ExactPrime.speed37
  | 70 => ExactUpper.speed76
  | 71 => ExactUpper.speed77
  | 72 => ExactPrime.speed38
  | 73 => ExactNorth.speed48
  | 74 => speed74
  | 75 => ExactEast.speed46
  | 76 => ExactNorth.speed49
  | 77 => speed77
  | 78 => ExactPrime.speed39
  | 79 => ExactEast.speed49
  | 80 => ExactPrime.speed40
  | 81 => ExactPrime.speed41
  | 82 => ExactWest.speed56
  | 83 => ExactPrime.speed42
  | 84 => speed84
  | 85 => ExactUpper.speed93
  | 86 => speed86
  | 87 => speed87
  | 88 => speed88
  | 89 => ExactUpper.speed98
  | 90 => speed90
  | 91 => ExactEast.speed53
  | 92 => ExactWest.speed58
  | 93 => ExactNorth.speed55
  | 94 => ExactNorth.speed56
  | 95 => ExactNorth.speed58
  | 96 => ExactWest.speed65
  | 97 => speed97
  | 98 => ExactPrime.speed45
  | 99 => ExactPrime.speed46
  | 100 => ExactNorth.speed62
  | 101 => ExactWest.speed70
  | 102 => ExactPrime.speed48
  | 103 => speed103
  | 104 => ExactEast.speed63
  | 105 => ExactPrime.speed49
  | 106 => ExactPrime.speed50
  | 107 => ExactPrime.speed51
  | 108 => ExactPrime.speed52
  | 109 => ExactWest.speed77
  | 110 => ExactPrime.speed53
  | 111 => ExactUpper.speed120
  | 112 => ExactPrime.speed54
  | 113 => speed113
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
  | 8 => Dynamic.line 715541752 1035328513
  | 9 => Dynamic.line 715541752 1038774402
  | 10 => Dynamic.line 715541752 1044098881
  | 11 => Dynamic.line 715541752 1048808849
  | 12 => Dynamic.line 715541752 1050668896
  | 13 => Dynamic.line 715541752 1061627175
  | 14 => Dynamic.line 715541752 1062876129
  | 15 => Dynamic.line 715541752 1066726361
  | 16 => Dynamic.line 715541752 1069535006
  | 17 => Dynamic.line 715541752 1073802710
  | 18 => Dynamic.line 715541752 1080301930
  | 19 => Dynamic.line 715541752 1095925298
  | 20 => Dynamic.line 715541752 1098659301
  | 21 => Dynamic.line 715541752 1122497217
  | 22 => Dynamic.line 728108832 1109117881
  | 23 => Dynamic.line 755077792 1109117881
  | 24 => Dynamic.line 755077792 1122497217
  | 25 => Dynamic.line 827755490 1122497217
  | 26 => Dynamic.line 886103352 1122497217
  | 27 => Dynamic.line 948683298 1122497217
  | 28 => Dynamic.line 1080301929 1095925298
  | 29 => Dynamic.line 1109117880 1122497217
  | 30 => Dynamic.line 1122497216 1359541321
  | 31 => Dynamic.line 1122497216 1480938606
  | 32 => Dynamic.line 1140175425 1371130921
  | 33 => Dynamic.line 1140175425 1405828085
  | 34 => Dynamic.line 1140175425 1444421200
  | 35 => Dynamic.line 1140175425 1480938606
  | 36 => Dynamic.line 1140175425 1494382533
  | 37 => Dynamic.line 1140175425 1514324653
  | 38 => Dynamic.line 1140175425 1586583877
  | 39 => Dynamic.line 1147714423 1586583877
  | 40 => Dynamic.line 1147714423 1599139894
  | 41 => Dynamic.line 1209159168 1655918445
  | 42 => Dynamic.line 1225587978 1655918445
  | 43 => Dynamic.line 1241799458 1655918445
  | 44 => Dynamic.line 1241799458 1667952606
  | 45 => Dynamic.line 1241799458 1685842785
  | 46 => Dynamic.line 1241799458 1715245142
  | 47 => Dynamic.line 1255669225 1666344864
  | 48 => Dynamic.line 1278539770 1695483396
  | 49 => Dynamic.line 1294088074 1695483396
  | 50 => Dynamic.line 1294088074 1707238690
  | 51 => Dynamic.line 1294088074 1713086088
  | 52 => Dynamic.line 1294088074 1728196732
  | 53 => Dynamic.line 1294088074 1734550070
  | 54 => Dynamic.line 1294088074 1753471969
  | 55 => Dynamic.line 1314085555 1734018699
  | 56 => Dynamic.line 1329218134 1734018699
  | 57 => Dynamic.line 1344180362 1734018699
  | 58 => Dynamic.line 1344180362 1745514494
  | 59 => Dynamic.line 1344180362 1756935073
  | 60 => Dynamic.line 1344180362 1766018361
  | 61 => Dynamic.line 1344180362 1790759853
  | 62 => Dynamic.line 1430652642 1829417116
  | 63 => Dynamic.line 1451470628 1829417116
  | 64 => Dynamic.line 1465184965 1829417116
  | 65 => Dynamic.line 1465184965 1840317088
  | 66 => Dynamic.line 1529802057 1858063509
  | 67 => Dynamic.line 1536229149 1829417116
  | 68 => Dynamic.line 1536229149 1856547060
  | 69 => Dynamic.line 1536229149 1869964434
  | 70 => Dynamic.line 1536229149 1883817132
  | 71 => Dynamic.line 1536229149 1894404124
  | 72 => Dynamic.line 1565980311 1858063509
  | 73 => Dynamic.line 1584390840 1987534739
  | 74 => Dynamic.line 1613162836 1627972462
  | 75 => Dynamic.line 1613162836 1987534739
  | 76 => Dynamic.line 1624330922 2000000001
  | 77 => Dynamic.line 1627972461 1858063509
  | 78 => Dynamic.line 1627972461 1987534739
  | 79 => Dynamic.line 1651196822 2000000001
  | 80 => Dynamic.line 1658401138 1987534739
  | 81 => Dynamic.line 1666868604 2000000001
  | 82 => Dynamic.line 1672857120 2000000001
  | 83 => Dynamic.line 1684770294 2000000001
  | 84 => Dynamic.line 1713086087 1728196732
  | 85 => Dynamic.line 1743911954 1985252857
  | 86 => Dynamic.line 1754203210 1985252857
  | 87 => Dynamic.line 1756935072 1766018361
  | 88 => Dynamic.line 1773479321 1800341330
  | 89 => Dynamic.line 1775721097 1994789567
  | 90 => Dynamic.line 1795892230 1800341330
  | 91 => Dynamic.line 1795892230 1985252857
  | 92 => Dynamic.line 1800341329 1807547760
  | 93 => Dynamic.line 1800341329 1985252857
  | 94 => Dynamic.line 1802549698 1994789567
  | 95 => Dynamic.line 1810299813 1994789567
  | 96 => Dynamic.line 1822423908 1985252857
  | 97 => Dynamic.line 1822423908 1995301708
  | 98 => Dynamic.line 1823521018 1985252857
  | 99 => Dynamic.line 1825713258 1985252857
  | 100 => Dynamic.line 1829889832 2000000001
  | 101 => Dynamic.line 1832808068 1994789567
  | 102 => Dynamic.line 1833353598 1994789567
  | 103 => Dynamic.line 1844585806 1858627666
  | 104 => Dynamic.line 1844585806 2000000001
  | 105 => Dynamic.line 1849656428 1985252857
  | 106 => Dynamic.line 1849656428 2000000001
  | 107 => Dynamic.line 1858627665 2000000001
  | 108 => Dynamic.line 1859888549 1994789567
  | 109 => Dynamic.line 1869357322 2000000001
  | 110 => Dynamic.line 1877364322 2000000001
  | 111 => Dynamic.line 1888915032 2000000001
  | 112 => Dynamic.line 1907878402 2000000001
  | 113 => Dynamic.line 1918332609 2000000001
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
  | 8 => ⟨_,ok8⟩
  | 9 => ⟨_,ok9⟩
  | 10 => ⟨_,ExactPrime.ok7⟩
  | 11 => ⟨_,ExactPrime.ok8⟩
  | 12 => ⟨_,ExactWest.ok10⟩
  | 13 => ⟨_,ExactWest.ok11⟩
  | 14 => ⟨_,ExactUpper.ok16⟩
  | 15 => ⟨_,ExactPrime.ok9⟩
  | 16 => ⟨_,ExactPrime.ok10⟩
  | 17 => ⟨_,ExactPrime.ok11⟩
  | 18 => ⟨_,ExactPrime.ok12⟩
  | 19 => ⟨_,ExactEast.ok13⟩
  | 20 => ⟨_,ExactUpper.ok23⟩
  | 21 => ⟨_,ExactPrime.ok13⟩
  | 22 => ⟨_,ok22⟩
  | 23 => ⟨_,ExactPrime.ok14⟩
  | 24 => ⟨_,ExactPrime.ok15⟩
  | 25 => ⟨_,ExactNorth.ok17⟩
  | 26 => ⟨_,ExactNorth.ok19⟩
  | 27 => ⟨_,ExactPrime.ok16⟩
  | 28 => ⟨_,ok28⟩
  | 29 => ⟨_,ExactEast.ok19⟩
  | 30 => ⟨_,ExactNorth.ok21⟩
  | 31 => ⟨_,ExactPrime.ok18⟩
  | 32 => ⟨_,ExactEast.ok23⟩
  | 33 => ⟨_,ExactNorth.ok23⟩
  | 34 => ⟨_,ExactNorth.ok24⟩
  | 35 => ⟨_,ExactPrime.ok19⟩
  | 36 => ⟨_,ExactWest.ok27⟩
  | 37 => ⟨_,ExactPrime.ok20⟩
  | 38 => ⟨_,ExactPrime.ok21⟩
  | 39 => ⟨_,ExactPrime.ok22⟩
  | 40 => ⟨_,ok40⟩
  | 41 => ⟨_,ExactPrime.ok23⟩
  | 42 => ⟨_,ExactWest.ok32⟩
  | 43 => ⟨_,ExactPrime.ok24⟩
  | 44 => ⟨_,ExactWest.ok34⟩
  | 45 => ⟨_,ExactPrime.ok25⟩
  | 46 => ⟨_,ExactUpper.ok50⟩
  | 47 => ⟨_,ExactPrime.ok26⟩
  | 48 => ⟨_,ok48⟩
  | 49 => ⟨_,ExactPrime.ok27⟩
  | 50 => ⟨_,ExactWest.ok38⟩
  | 51 => ⟨_,ExactPrime.ok28⟩
  | 52 => ⟨_,ExactEast.ok35⟩
  | 53 => ⟨_,ExactUpper.ok55⟩
  | 54 => ⟨_,ExactNorth.ok35⟩
  | 55 => ⟨_,ExactPrime.ok29⟩
  | 56 => ⟨_,ExactWest.ok41⟩
  | 57 => ⟨_,ExactPrime.ok31⟩
  | 58 => ⟨_,ExactWest.ok43⟩
  | 59 => ⟨_,ExactPrime.ok32⟩
  | 60 => ⟨_,ExactEast.ok39⟩
  | 61 => ⟨_,ExactNorth.ok39⟩
  | 62 => ⟨_,ExactPrime.ok33⟩
  | 63 => ⟨_,ExactWest.ok46⟩
  | 64 => ⟨_,ExactPrime.ok34⟩
  | 65 => ⟨_,ok65⟩
  | 66 => ⟨_,ExactNorth.ok43⟩
  | 67 => ⟨_,ExactPrime.ok35⟩
  | 68 => ⟨_,ExactPrime.ok36⟩
  | 69 => ⟨_,ExactPrime.ok37⟩
  | 70 => ⟨_,ExactUpper.ok76⟩
  | 71 => ⟨_,ExactUpper.ok77⟩
  | 72 => ⟨_,ExactPrime.ok38⟩
  | 73 => ⟨_,ExactNorth.ok48⟩
  | 74 => ⟨_,ok74⟩
  | 75 => ⟨_,ExactEast.ok46⟩
  | 76 => ⟨_,ExactNorth.ok49⟩
  | 77 => ⟨_,ok77⟩
  | 78 => ⟨_,ExactPrime.ok39⟩
  | 79 => ⟨_,ExactEast.ok49⟩
  | 80 => ⟨_,ExactPrime.ok40⟩
  | 81 => ⟨_,ExactPrime.ok41⟩
  | 82 => ⟨_,ExactWest.ok56⟩
  | 83 => ⟨_,ExactPrime.ok42⟩
  | 84 => ⟨_,ok84⟩
  | 85 => ⟨_,ExactUpper.ok93⟩
  | 86 => ⟨_,ok86⟩
  | 87 => ⟨_,ok87⟩
  | 88 => ⟨_,ok88⟩
  | 89 => ⟨_,ExactUpper.ok98⟩
  | 90 => ⟨_,ok90⟩
  | 91 => ⟨_,ExactEast.ok53⟩
  | 92 => ⟨_,ExactWest.ok58⟩
  | 93 => ⟨_,ExactNorth.ok55⟩
  | 94 => ⟨_,ExactNorth.ok56⟩
  | 95 => ⟨_,ExactNorth.ok58⟩
  | 96 => ⟨_,ExactWest.ok65⟩
  | 97 => ⟨_,ok97⟩
  | 98 => ⟨_,ExactPrime.ok45⟩
  | 99 => ⟨_,ExactPrime.ok46⟩
  | 100 => ⟨_,ExactNorth.ok62⟩
  | 101 => ⟨_,ExactWest.ok70⟩
  | 102 => ⟨_,ExactPrime.ok48⟩
  | 103 => ⟨_,ok103⟩
  | 104 => ⟨_,ExactEast.ok63⟩
  | 105 => ⟨_,ExactPrime.ok49⟩
  | 106 => ⟨_,ExactPrime.ok50⟩
  | 107 => ⟨_,ExactPrime.ok51⟩
  | 108 => ⟨_,ExactPrime.ok52⟩
  | 109 => ⟨_,ExactWest.ok77⟩
  | 110 => ⟨_,ExactPrime.ok53⟩
  | 111 => ⟨_,ExactUpper.ok120⟩
  | 112 => ⟨_,ExactPrime.ok54⟩
  | 113 => ⟨_,ok113⟩
  | _+114 => ⟨_,ExactPrime.ok0⟩

def catalog : Dynamic.Catalog := ⟨cat, knots, valid⟩

end
end Thomson18.Ordered.ExactCentral
