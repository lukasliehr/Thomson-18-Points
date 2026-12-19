import T18.OrderedDynamic
import T18.OrderedNorthTable01
import T18.OrderedPrimeCatalog

namespace Thomson18.Ordered.ExactNorth
noncomputable section
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 30000

theorem code5 : Leaf.catalogCheck speed5 (Dynamic.columns col5) = true := by decide +kernel
theorem ok5 : Leaf.ValidTable speed5 (Dynamic.line 715541752 1016713168) (Leaf.readCols (Dynamic.columns col5)) :=
  Dynamic.table code5 rows5

theorem code17 : Leaf.catalogCheck speed17 (Dynamic.columns col17) = true := by decide +kernel
theorem ok17 : Leaf.ValidTable speed17 (Dynamic.line 827755490 1122497217) (Leaf.readCols (Dynamic.columns col17)) :=
  Dynamic.table code17 rows17

theorem code18 : Leaf.catalogCheck speed18 (Dynamic.columns col18) = true := by decide +kernel
theorem ok18 : Leaf.ValidTable speed18 (Dynamic.line 886103352 948683299) (Leaf.readCols (Dynamic.columns col18)) :=
  Dynamic.table code18 rows18

theorem code19 : Leaf.catalogCheck speed19 (Dynamic.columns col19) = true := by decide +kernel
theorem ok19 : Leaf.ValidTable speed19 (Dynamic.line 886103352 1122497217) (Leaf.readCols (Dynamic.columns col19)) :=
  Dynamic.table code19 rows19

theorem code20 : Leaf.catalogCheck speed20 (Dynamic.columns col20) = true := by decide +kernel
theorem ok20 : Leaf.ValidTable speed20 (Dynamic.line 1122497216 1342517264) (Leaf.readCols (Dynamic.columns col20)) :=
  Dynamic.table code20 rows20

theorem code21 : Leaf.catalogCheck speed21 (Dynamic.columns col21) = true := by decide +kernel
theorem ok21 : Leaf.ValidTable speed21 (Dynamic.line 1122497216 1359541321) (Leaf.readCols (Dynamic.columns col21)) :=
  Dynamic.table code21 rows21

theorem code23 : Leaf.catalogCheck speed23 (Dynamic.columns col23) = true := by decide +kernel
theorem ok23 : Leaf.ValidTable speed23 (Dynamic.line 1140175425 1405828085) (Leaf.readCols (Dynamic.columns col23)) :=
  Dynamic.table code23 rows23

theorem code24 : Leaf.catalogCheck speed24 (Dynamic.columns col24) = true := by decide +kernel
theorem ok24 : Leaf.ValidTable speed24 (Dynamic.line 1140175425 1444421200) (Leaf.readCols (Dynamic.columns col24)) :=
  Dynamic.table code24 rows24

theorem code35 : Leaf.catalogCheck speed35 (Dynamic.columns col35) = true := by decide +kernel
theorem ok35 : Leaf.ValidTable speed35 (Dynamic.line 1294088074 1753471969) (Leaf.readCols (Dynamic.columns col35)) :=
  Dynamic.table code35 rows35

theorem code39 : Leaf.catalogCheck speed39 (Dynamic.columns col39) = true := by decide +kernel
theorem ok39 : Leaf.ValidTable speed39 (Dynamic.line 1344180362 1790759853) (Leaf.readCols (Dynamic.columns col39)) :=
  Dynamic.table code39 rows39

theorem code40 : Leaf.catalogCheck speed40 (Dynamic.columns col40) = true := by decide +kernel
theorem ok40 : Leaf.ValidTable speed40 (Dynamic.line 1371130920 1405828085) (Leaf.readCols (Dynamic.columns col40)) :=
  Dynamic.table code40 rows40

theorem code43 : Leaf.catalogCheck speed43 (Dynamic.columns col43) = true := by decide +kernel
theorem ok43 : Leaf.ValidTable speed43 (Dynamic.line 1529802057 1858063509) (Leaf.readCols (Dynamic.columns col43)) :=
  Dynamic.table code43 rows43

theorem code48 : Leaf.catalogCheck speed48 (Dynamic.columns col48) = true := by decide +kernel
theorem ok48 : Leaf.ValidTable speed48 (Dynamic.line 1584390840 1987534739) (Leaf.readCols (Dynamic.columns col48)) :=
  Dynamic.table code48 rows48

theorem code49 : Leaf.catalogCheck speed49 (Dynamic.columns col49) = true := by decide +kernel
theorem ok49 : Leaf.ValidTable speed49 (Dynamic.line 1624330922 2000000001) (Leaf.readCols (Dynamic.columns col49)) :=
  Dynamic.table code49 rows49

theorem code54 : Leaf.catalogCheck speed54 (Dynamic.columns col54) = true := by decide +kernel
theorem ok54 : Leaf.ValidTable speed54 (Dynamic.line 1780232822 1985252857) (Leaf.readCols (Dynamic.columns col54)) :=
  Dynamic.table code54 rows54

theorem code55 : Leaf.catalogCheck speed55 (Dynamic.columns col55) = true := by decide +kernel
theorem ok55 : Leaf.ValidTable speed55 (Dynamic.line 1800341329 1985252857) (Leaf.readCols (Dynamic.columns col55)) :=
  Dynamic.table code55 rows55

theorem code56 : Leaf.catalogCheck speed56 (Dynamic.columns col56) = true := by decide +kernel
theorem ok56 : Leaf.ValidTable speed56 (Dynamic.line 1802549698 1994789567) (Leaf.readCols (Dynamic.columns col56)) :=
  Dynamic.table code56 rows56

theorem code58 : Leaf.catalogCheck speed58 (Dynamic.columns col58) = true := by decide +kernel
theorem ok58 : Leaf.ValidTable speed58 (Dynamic.line 1810299813 1994789567) (Leaf.readCols (Dynamic.columns col58)) :=
  Dynamic.table code58 rows58

theorem code59 : Leaf.catalogCheck speed59 (Dynamic.columns col59) = true := by decide +kernel
theorem ok59 : Leaf.ValidTable speed59 (Dynamic.line 1817466757 1994789567) (Leaf.readCols (Dynamic.columns col59)) :=
  Dynamic.table code59 rows59

theorem code62 : Leaf.catalogCheck speed62 (Dynamic.columns col62) = true := by decide +kernel
theorem ok62 : Leaf.ValidTable speed62 (Dynamic.line 1829889832 2000000001) (Leaf.readCols (Dynamic.columns col62)) :=
  Dynamic.table code62 rows62

theorem code68 : Leaf.catalogCheck speed68 (Dynamic.columns col68) = true := by decide +kernel
theorem ok68 : Leaf.ValidTable speed68 (Dynamic.line 1869964433 1894404124) (Leaf.readCols (Dynamic.columns col68)) :=
  Dynamic.table code68 rows68

def cat : Nat → Nat → Nat
  | 0 => ExactPrime.speed0
  | 1 => ExactPrime.speed1
  | 2 => ExactPrime.speed2
  | 3 => ExactPrime.speed3
  | 4 => ExactPrime.speed4
  | 5 => speed5
  | 6 => ExactPrime.speed5
  | 7 => ExactPrime.speed6
  | 8 => ExactPrime.speed7
  | 9 => ExactPrime.speed8
  | 10 => ExactPrime.speed9
  | 11 => ExactPrime.speed10
  | 12 => ExactPrime.speed11
  | 13 => ExactPrime.speed12
  | 14 => ExactPrime.speed13
  | 15 => ExactPrime.speed14
  | 16 => ExactPrime.speed15
  | 17 => speed17
  | 18 => speed18
  | 19 => speed19
  | 20 => speed20
  | 21 => speed21
  | 22 => ExactPrime.speed18
  | 23 => speed23
  | 24 => speed24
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
  | 40 => speed40
  | 41 => ExactPrime.speed33
  | 42 => ExactPrime.speed34
  | 43 => speed43
  | 44 => ExactPrime.speed35
  | 45 => ExactPrime.speed36
  | 46 => ExactPrime.speed37
  | 47 => ExactPrime.speed38
  | 48 => speed48
  | 49 => speed49
  | 50 => ExactPrime.speed39
  | 51 => ExactPrime.speed40
  | 52 => ExactPrime.speed41
  | 53 => ExactPrime.speed42
  | 54 => speed54
  | 55 => speed55
  | 56 => speed56
  | 57 => ExactPrime.speed43
  | 58 => speed58
  | 59 => speed59
  | 60 => ExactPrime.speed45
  | 61 => ExactPrime.speed46
  | 62 => speed62
  | 63 => ExactPrime.speed48
  | 64 => ExactPrime.speed49
  | 65 => ExactPrime.speed50
  | 66 => ExactPrime.speed51
  | 67 => ExactPrime.speed52
  | 68 => speed68
  | 69 => ExactPrime.speed53
  | 70 => ExactPrime.speed54
  | _ => ExactPrime.speed0

def knots : Nat → Nat → ℤ
  | 0 => Dynamic.line 715541752 953784915
  | 1 => Dynamic.line 715541752 978624374
  | 2 => Dynamic.line 715541752 981786702
  | 3 => Dynamic.line 715541752 993505037
  | 4 => Dynamic.line 715541752 999852822
  | 5 => Dynamic.line 715541752 1016713168
  | 6 => Dynamic.line 715541752 1024648783
  | 7 => Dynamic.line 715541752 1029516940
  | 8 => Dynamic.line 715541752 1044098881
  | 9 => Dynamic.line 715541752 1048808849
  | 10 => Dynamic.line 715541752 1066726361
  | 11 => Dynamic.line 715541752 1069535006
  | 12 => Dynamic.line 715541752 1073802710
  | 13 => Dynamic.line 715541752 1080301930
  | 14 => Dynamic.line 715541752 1122497217
  | 15 => Dynamic.line 755077792 1109117881
  | 16 => Dynamic.line 755077792 1122497217
  | 17 => Dynamic.line 827755490 1122497217
  | 18 => Dynamic.line 886103352 948683299
  | 19 => Dynamic.line 886103352 1122497217
  | 20 => Dynamic.line 1122497216 1342517264
  | 21 => Dynamic.line 1122497216 1359541321
  | 22 => Dynamic.line 1122497216 1480938606
  | 23 => Dynamic.line 1140175425 1405828085
  | 24 => Dynamic.line 1140175425 1444421200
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
  | 35 => Dynamic.line 1294088074 1753471969
  | 36 => Dynamic.line 1314085555 1734018699
  | 37 => Dynamic.line 1344180362 1734018699
  | 38 => Dynamic.line 1344180362 1756935073
  | 39 => Dynamic.line 1344180362 1790759853
  | 40 => Dynamic.line 1371130920 1405828085
  | 41 => Dynamic.line 1430652642 1829417116
  | 42 => Dynamic.line 1465184965 1829417116
  | 43 => Dynamic.line 1529802057 1858063509
  | 44 => Dynamic.line 1536229149 1829417116
  | 45 => Dynamic.line 1536229149 1856547060
  | 46 => Dynamic.line 1536229149 1869964434
  | 47 => Dynamic.line 1565980311 1858063509
  | 48 => Dynamic.line 1584390840 1987534739
  | 49 => Dynamic.line 1624330922 2000000001
  | 50 => Dynamic.line 1627972461 1987534739
  | 51 => Dynamic.line 1658401138 1987534739
  | 52 => Dynamic.line 1666868604 2000000001
  | 53 => Dynamic.line 1684770294 2000000001
  | 54 => Dynamic.line 1780232822 1985252857
  | 55 => Dynamic.line 1800341329 1985252857
  | 56 => Dynamic.line 1802549698 1994789567
  | 57 => Dynamic.line 1807547759 1985252857
  | 58 => Dynamic.line 1810299813 1994789567
  | 59 => Dynamic.line 1817466757 1994789567
  | 60 => Dynamic.line 1823521018 1985252857
  | 61 => Dynamic.line 1825713258 1985252857
  | 62 => Dynamic.line 1829889832 2000000001
  | 63 => Dynamic.line 1833353598 1994789567
  | 64 => Dynamic.line 1849656428 1985252857
  | 65 => Dynamic.line 1849656428 2000000001
  | 66 => Dynamic.line 1858627665 2000000001
  | 67 => Dynamic.line 1859888549 1994789567
  | 68 => Dynamic.line 1869964433 1894404124
  | 69 => Dynamic.line 1877364322 2000000001
  | 70 => Dynamic.line 1907878402 2000000001
  | _ => Dynamic.line 715541752 953784915

theorem valid : ∀ k, ∃ B, Leaf.ValidTable (cat k) (knots k) B
  | 0 => ⟨_,ExactPrime.ok0⟩
  | 1 => ⟨_,ExactPrime.ok1⟩
  | 2 => ⟨_,ExactPrime.ok2⟩
  | 3 => ⟨_,ExactPrime.ok3⟩
  | 4 => ⟨_,ExactPrime.ok4⟩
  | 5 => ⟨_,ok5⟩
  | 6 => ⟨_,ExactPrime.ok5⟩
  | 7 => ⟨_,ExactPrime.ok6⟩
  | 8 => ⟨_,ExactPrime.ok7⟩
  | 9 => ⟨_,ExactPrime.ok8⟩
  | 10 => ⟨_,ExactPrime.ok9⟩
  | 11 => ⟨_,ExactPrime.ok10⟩
  | 12 => ⟨_,ExactPrime.ok11⟩
  | 13 => ⟨_,ExactPrime.ok12⟩
  | 14 => ⟨_,ExactPrime.ok13⟩
  | 15 => ⟨_,ExactPrime.ok14⟩
  | 16 => ⟨_,ExactPrime.ok15⟩
  | 17 => ⟨_,ok17⟩
  | 18 => ⟨_,ok18⟩
  | 19 => ⟨_,ok19⟩
  | 20 => ⟨_,ok20⟩
  | 21 => ⟨_,ok21⟩
  | 22 => ⟨_,ExactPrime.ok18⟩
  | 23 => ⟨_,ok23⟩
  | 24 => ⟨_,ok24⟩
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
  | 40 => ⟨_,ok40⟩
  | 41 => ⟨_,ExactPrime.ok33⟩
  | 42 => ⟨_,ExactPrime.ok34⟩
  | 43 => ⟨_,ok43⟩
  | 44 => ⟨_,ExactPrime.ok35⟩
  | 45 => ⟨_,ExactPrime.ok36⟩
  | 46 => ⟨_,ExactPrime.ok37⟩
  | 47 => ⟨_,ExactPrime.ok38⟩
  | 48 => ⟨_,ok48⟩
  | 49 => ⟨_,ok49⟩
  | 50 => ⟨_,ExactPrime.ok39⟩
  | 51 => ⟨_,ExactPrime.ok40⟩
  | 52 => ⟨_,ExactPrime.ok41⟩
  | 53 => ⟨_,ExactPrime.ok42⟩
  | 54 => ⟨_,ok54⟩
  | 55 => ⟨_,ok55⟩
  | 56 => ⟨_,ok56⟩
  | 57 => ⟨_,ExactPrime.ok43⟩
  | 58 => ⟨_,ok58⟩
  | 59 => ⟨_,ok59⟩
  | 60 => ⟨_,ExactPrime.ok45⟩
  | 61 => ⟨_,ExactPrime.ok46⟩
  | 62 => ⟨_,ok62⟩
  | 63 => ⟨_,ExactPrime.ok48⟩
  | 64 => ⟨_,ExactPrime.ok49⟩
  | 65 => ⟨_,ExactPrime.ok50⟩
  | 66 => ⟨_,ExactPrime.ok51⟩
  | 67 => ⟨_,ExactPrime.ok52⟩
  | 68 => ⟨_,ok68⟩
  | 69 => ⟨_,ExactPrime.ok53⟩
  | 70 => ⟨_,ExactPrime.ok54⟩
  | _+71 => ⟨_,ExactPrime.ok0⟩

def catalog : Dynamic.Catalog := ⟨cat, knots, valid⟩

end
end Thomson18.Ordered.ExactNorth
