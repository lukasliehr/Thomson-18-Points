import T18.OrderedBatch
import T18.OrderedSmall12Table01
import T18.OrderedBroadTable04
import T18.OrderedCentralTable01
import T18.OrderedEastTable00
import T18.OrderedNorthTable01
import T18.OrderedPrimeTable04
import T18.OrderedSmall04Table01
import T18.OrderedSmall05Table02
import T18.OrderedSmall06Table02
import T18.OrderedSmall07Table04
import T18.OrderedSmall08Table04
import T18.OrderedSmall09Table04
import T18.OrderedSmall10Table03
import T18.OrderedSmall11Table00
import T18.OrderedUpperTable05
import T18.OrderedWestTable01

namespace Thomson18.Ordered.ExactSmall12
noncomputable section
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 30000

/- Route the table byte by its upper and lower nibbles. -/

def words0 : Nat → (Nat → Nat)
  | 0 => ExactPrime.speed2
  | 1 => ExactWest.speed3
  | 2 => ExactPrime.speed3
  | 3 => ExactNorth.speed5
  | 4 => ExactBroad.speed9
  | 5 => ExactSmall09.speed6
  | 6 => ExactSmall05.speed17
  | 7 => ExactCentral.speed8
  | 8 => ExactSmall05.speed20
  | 9 => ExactCentral.speed9
  | 10 => ExactSmall08.speed22
  | 11 => ExactPrime.speed7
  | 12 => ExactPrime.speed8
  | 13 => ExactWest.speed10
  | 14 => ExactPrime.speed10
  | 15 => ExactUpper.speed20
  | _ => ExactPrime.speed2

def leftEnds0 : Nat → Nat
  | 0 => 715541752
  | 1 => 715541752
  | 2 => 715541752
  | 3 => 715541752
  | 4 => 715541752
  | 5 => 715541752
  | 6 => 715541752
  | 7 => 715541752
  | 8 => 715541752
  | 9 => 715541752
  | 10 => 715541752
  | 11 => 715541752
  | 12 => 715541752
  | 13 => 715541752
  | 14 => 715541752
  | 15 => 715541752
  | _ => 715541752

def rightEnds0 : Nat → Nat
  | 0 => 981786702
  | 1 => 989800821
  | 2 => 993505037
  | 3 => 1016713168
  | 4 => 1022597509
  | 5 => 1025527018
  | 6 => 1032426815
  | 7 => 1035328513
  | 8 => 1035882358
  | 9 => 1038774402
  | 10 => 1043889680
  | 11 => 1044098881
  | 12 => 1048808849
  | 13 => 1050668896
  | 14 => 1069535006
  | 15 => 1071403346
  | _ => 981786702
def page0 : Lite.Bank := ⟨words0,leftEnds0,rightEnds0⟩

def words1 : Nat → (Nat → Nat)
  | 0 => ExactPrime.speed11
  | 1 => ExactPrime.speed13
  | 2 => ExactCentral.speed22
  | 3 => ExactPrime.speed15
  | 4 => ExactSmall04.speed39
  | 5 => ExactPrime.speed16
  | 6 => ExactSmall05.speed57
  | 7 => ExactPrime.speed18
  | 8 => ExactSmall07.speed19
  | 9 => ExactSmall10.speed36
  | 10 => ExactSmall10.speed37
  | 11 => ExactSmall07.speed20
  | 12 => ExactSmall07.speed23
  | 13 => ExactSmall10.speed41
  | 14 => speed30
  | 15 => ExactEast.speed23
  | _ => ExactPrime.speed11

def leftEnds1 : Nat → Nat
  | 0 => 715541752
  | 1 => 715541752
  | 2 => 728108832
  | 3 => 755077792
  | 4 => 853919874
  | 5 => 948683298
  | 6 => 1122497216
  | 7 => 1122497216
  | 8 => 1122497216
  | 9 => 1122497216
  | 10 => 1122497216
  | 11 => 1122497216
  | 12 => 1140175425
  | 13 => 1140175425
  | 14 => 1140175425
  | 15 => 1140175425
  | _ => 715541752

def rightEnds1 : Nat → Nat
  | 0 => 1073802710
  | 1 => 1122497217
  | 2 => 1109117881
  | 3 => 1122497217
  | 4 => 1122497217
  | 5 => 1122497217
  | 6 => 1432603436
  | 7 => 1480938606
  | 8 => 1531397778
  | 9 => 1603855543
  | 10 => 1658064882
  | 11 => 1836305626
  | 12 => 1255669226
  | 13 => 1294088075
  | 14 => 1344160327
  | 15 => 1371130921
  | _ => 1073802710
def page1 : Lite.Bank := ⟨words1,leftEnds1,rightEnds1⟩

def words2 : Nat → (Nat → Nat)
  | 0 => ExactBroad.speed32
  | 1 => ExactPrime.speed19
  | 2 => ExactWest.speed27
  | 3 => ExactPrime.speed20
  | 4 => ExactSmall07.speed26
  | 5 => ExactSmall08.speed58
  | 6 => ExactPrime.speed21
  | 7 => ExactSmall07.speed28
  | 8 => ExactSmall07.speed29
  | 9 => ExactSmall09.speed40
  | 10 => ExactUpper.speed42
  | 11 => ExactSmall07.speed31
  | 12 => ExactSmall09.speed43
  | 13 => ExactSmall10.speed56
  | 14 => ExactSmall07.speed32
  | 15 => ExactSmall09.speed45
  | _ => ExactBroad.speed32

def leftEnds2 : Nat → Nat
  | 0 => 1140175425
  | 1 => 1140175425
  | 2 => 1140175425
  | 3 => 1140175425
  | 4 => 1140175425
  | 5 => 1140175425
  | 6 => 1140175425
  | 7 => 1140175425
  | 8 => 1140175425
  | 9 => 1140175425
  | 10 => 1140175425
  | 11 => 1140175425
  | 12 => 1140175425
  | 13 => 1140175425
  | 14 => 1140175425
  | 15 => 1140175425
  | _ => 1140175425

def rightEnds2 : Nat → Nat
  | 0 => 1474568616
  | 1 => 1480938606
  | 2 => 1494382533
  | 3 => 1514324653
  | 4 => 1531397778
  | 5 => 1561787167
  | 6 => 1586583877
  | 7 => 1590989755
  | 8 => 1603855543
  | 9 => 1611320143
  | 10 => 1655918445
  | 11 => 1658064882
  | 12 => 1663484041
  | 13 => 1692113589
  | 14 => 1695483396
  | 15 => 1696245383
  | _ => 1474568616
def page2 : Lite.Bank := ⟨words2,leftEnds2,rightEnds2⟩

def words3 : Nat → (Nat → Nat)
  | 0 => ExactSmall10.speed58
  | 1 => ExactSmall10.speed59
  | 2 => ExactSmall09.speed46
  | 3 => ExactSmall10.speed60
  | 4 => ExactSmall09.speed47
  | 5 => ExactSmall07.speed33
  | 6 => ExactSmall10.speed62
  | 7 => ExactSmall07.speed34
  | 8 => ExactSmall09.speed49
  | 9 => ExactSmall07.speed35
  | 10 => ExactPrime.speed22
  | 11 => ExactSmall07.speed37
  | 12 => ExactCentral.speed40
  | 13 => ExactBroad.speed41
  | 14 => ExactSmall07.speed38
  | 15 => ExactSmall09.speed55
  | _ => ExactSmall10.speed58

def leftEnds3 : Nat → Nat
  | 0 => 1140175425
  | 1 => 1140175425
  | 2 => 1140175425
  | 3 => 1140175425
  | 4 => 1140175425
  | 5 => 1140175425
  | 6 => 1140175425
  | 7 => 1140175425
  | 8 => 1140175425
  | 9 => 1140175425
  | 10 => 1147714423
  | 11 => 1147714423
  | 12 => 1147714423
  | 13 => 1147714423
  | 14 => 1147714423
  | 15 => 1147714423
  | _ => 1140175425

def rightEnds3 : Nat → Nat
  | 0 => 1715245142
  | 1 => 1718343739
  | 2 => 1718739624
  | 3 => 1728775273
  | 4 => 1731665079
  | 5 => 1734018699
  | 6 => 1742073721
  | 7 => 1827487514
  | 8 => 1829417116
  | 9 => 1836305626
  | 10 => 1586583877
  | 11 => 1590989755
  | 12 => 1599139894
  | 13 => 1617791210
  | 14 => 1692113589
  | 15 => 1696245383
  | _ => 1715245142
def page3 : Lite.Bank := ⟨words3,leftEnds3,rightEnds3⟩

def words4 : Nat → (Nat → Nat)
  | 0 => ExactSmall09.speed56
  | 1 => ExactPrime.speed23
  | 2 => ExactUpper.speed47
  | 3 => speed67
  | 4 => ExactSmall08.speed73
  | 5 => speed69
  | 6 => ExactSmall07.speed39
  | 7 => ExactSmall10.speed76
  | 8 => ExactSmall07.speed40
  | 9 => ExactSmall07.speed41
  | 10 => ExactWest.speed32
  | 11 => ExactPrime.speed24
  | 12 => ExactWest.speed34
  | 13 => ExactPrime.speed25
  | 14 => ExactUpper.speed50
  | 15 => ExactSmall08.speed80
  | _ => ExactSmall09.speed56

def leftEnds4 : Nat → Nat
  | 0 => 1147714423
  | 1 => 1209159168
  | 2 => 1222564494
  | 3 => 1224744871
  | 4 => 1224744871
  | 5 => 1224744871
  | 6 => 1224744871
  | 7 => 1224744871
  | 8 => 1224744871
  | 9 => 1224744871
  | 10 => 1225587978
  | 11 => 1241799458
  | 12 => 1241799458
  | 13 => 1241799458
  | 14 => 1241799458
  | 15 => 1241799458
  | _ => 1147714423

def rightEnds4 : Nat → Nat
  | 0 => 1836305626
  | 1 => 1655918445
  | 2 => 1695483396
  | 3 => 1294088075
  | 4 => 1344180363
  | 5 => 1359693710
  | 6 => 1734018699
  | 7 => 1756935073
  | 8 => 1829417116
  | 9 => 1858063509
  | 10 => 1655918445
  | 11 => 1655918445
  | 12 => 1667952606
  | 13 => 1685842785
  | 14 => 1715245142
  | 15 => 1718739624
  | _ => 1836305626
def page4 : Lite.Bank := ⟨words4,leftEnds4,rightEnds4⟩

def words5 : Nat → (Nat → Nat)
  | 0 => ExactSmall09.speed68
  | 1 => ExactSmall08.speed82
  | 2 => ExactPrime.speed26
  | 3 => ExactSmall07.speed45
  | 4 => ExactBroad.speed53
  | 5 => ExactSmall08.speed86
  | 6 => ExactSmall09.speed72
  | 7 => ExactCentral.speed48
  | 8 => ExactSmall10.speed88
  | 9 => ExactSmall10.speed89
  | 10 => ExactSmall10.speed90
  | 11 => ExactPrime.speed27
  | 12 => ExactWest.speed38
  | 13 => ExactBroad.speed56
  | 14 => ExactBroad.speed57
  | 15 => ExactNorth.speed35
  | _ => ExactSmall09.speed68

def leftEnds5 : Nat → Nat
  | 0 => 1241799458
  | 1 => 1254058987
  | 2 => 1255669225
  | 3 => 1255669225
  | 4 => 1262800041
  | 5 => 1269181172
  | 6 => 1276974527
  | 7 => 1278539770
  | 8 => 1280884047
  | 9 => 1280884047
  | 10 => 1280884047
  | 11 => 1294088074
  | 12 => 1294088074
  | 13 => 1294088074
  | 14 => 1294088074
  | 15 => 1294088074
  | _ => 1241799458

def rightEnds5 : Nat → Nat
  | 0 => 1836305626
  | 1 => 1695483396
  | 2 => 1666344864
  | 3 => 1718343739
  | 4 => 1695483396
  | 5 => 1734018699
  | 6 => 1695483396
  | 7 => 1695483396
  | 8 => 1294088075
  | 9 => 1728775273
  | 10 => 1836305626
  | 11 => 1695483396
  | 12 => 1707238690
  | 13 => 1728775273
  | 14 => 1731665079
  | 15 => 1753471969
  | _ => 1836305626
def page5 : Lite.Bank := ⟨words5,leftEnds5,rightEnds5⟩

def words6 : Nat → (Nat → Nat)
  | 0 => ExactSmall08.speed94
  | 1 => ExactSmall09.speed79
  | 2 => ExactSmall07.speed48
  | 3 => ExactBroad.speed63
  | 4 => ExactPrime.speed29
  | 5 => ExactWest.speed41
  | 6 => ExactSmall08.speed103
  | 7 => ExactSmall05.speed111
  | 8 => ExactPrime.speed31
  | 9 => ExactWest.speed43
  | 10 => ExactPrime.speed32
  | 11 => ExactSmall09.speed88
  | 12 => ExactNorth.speed39
  | 13 => ExactSmall05.speed117
  | 14 => ExactSmall08.speed111
  | 15 => ExactSmall09.speed93
  | _ => ExactSmall08.speed94

def leftEnds6 : Nat → Nat
  | 0 => 1294088074
  | 1 => 1294088074
  | 2 => 1294088074
  | 3 => 1298776673
  | 4 => 1314085555
  | 5 => 1329218134
  | 6 => 1338942487
  | 7 => 1344160326
  | 8 => 1344180362
  | 9 => 1344180362
  | 10 => 1344180362
  | 11 => 1344180362
  | 12 => 1344180362
  | 13 => 1344180362
  | 14 => 1359693709
  | 15 => 1387359716
  | _ => 1294088074

def rightEnds6 : Nat → Nat
  | 0 => 1767106094
  | 1 => 1836305626
  | 2 => 1858063509
  | 3 => 1734018699
  | 4 => 1734018699
  | 5 => 1734018699
  | 6 => 1829417116
  | 7 => 1829417116
  | 8 => 1734018699
  | 9 => 1745514494
  | 10 => 1756935073
  | 11 => 1759778637
  | 12 => 1790759853
  | 13 => 1858063509
  | 14 => 1829417116
  | 15 => 1829417116
  | _ => 1767106094
def page6 : Lite.Bank := ⟨words6,leftEnds6,rightEnds6⟩

def words7 : Nat → (Nat → Nat)
  | 0 => ExactUpper.speed65
  | 1 => ExactSmall10.speed114
  | 2 => ExactBroad.speed70
  | 3 => ExactBroad.speed72
  | 4 => ExactPrime.speed33
  | 5 => speed117
  | 6 => ExactWest.speed46
  | 7 => ExactSmall09.speed97
  | 8 => ExactPrime.speed34
  | 9 => ExactCentral.speed65
  | 10 => ExactBroad.speed77
  | 11 => ExactUpper.speed71
  | 12 => ExactNorth.speed43
  | 13 => ExactSmall10.speed123
  | 14 => ExactSmall07.speed62
  | 15 => ExactSmall10.speed127
  | _ => ExactUpper.speed65

def leftEnds7 : Nat → Nat
  | 0 => 1391677758
  | 1 => 1391677758
  | 2 => 1408107589
  | 3 => 1424347915
  | 4 => 1430652642
  | 5 => 1432603435
  | 6 => 1451470628
  | 7 => 1458867484
  | 8 => 1465184965
  | 9 => 1465184965
  | 10 => 1465184965
  | 11 => 1465706087
  | 12 => 1529802057
  | 13 => 1531397777
  | 14 => 1536229149
  | 15 => 1536229149
  | _ => 1391677758

def rightEnds7 : Nat → Nat
  | 0 => 1829417116
  | 1 => 1858063509
  | 2 => 1829417116
  | 3 => 1829417116
  | 4 => 1829417116
  | 5 => 1603855543
  | 6 => 1829417116
  | 7 => 1858063509
  | 8 => 1829417116
  | 9 => 1840317088
  | 10 => 1858063509
  | 11 => 1858063509
  | 12 => 1858063509
  | 13 => 1658064882
  | 14 => 1658401139
  | 15 => 1676075447
  | _ => 1829417116
def page7 : Lite.Bank := ⟨words7,leftEnds7,rightEnds7⟩

def words8 : Nat → (Nat → Nat)
  | 0 => ExactSmall07.speed64
  | 1 => ExactSmall05.speed140
  | 2 => ExactUpper.speed77
  | 3 => ExactSmall08.speed136
  | 4 => ExactSmall09.speed110
  | 5 => ExactUpper.speed79
  | 6 => ExactSmall09.speed112
  | 7 => ExactSmall05.speed144
  | 8 => speed136
  | 9 => speed137
  | 10 => ExactSmall04.speed126
  | 11 => ExactUpper.speed83
  | 12 => speed140
  | 13 => ExactNorth.speed49
  | 14 => ExactSmall10.speed144
  | 15 => ExactSmall07.speed69
  | _ => ExactSmall07.speed64

def leftEnds8 : Nat → Nat
  | 0 => 1536229149
  | 1 => 1536229149
  | 2 => 1536229149
  | 3 => 1536229149
  | 4 => 1536229149
  | 5 => 1536229149
  | 6 => 1536229149
  | 7 => 1536229149
  | 8 => 1586583876
  | 9 => 1586583876
  | 10 => 1594457379
  | 11 => 1599466891
  | 12 => 1603855542
  | 13 => 1624330922
  | 14 => 1645081863
  | 15 => 1645081863
  | _ => 1536229149

def rightEnds8 : Nat → Nat
  | 0 => 1683800884
  | 1 => 1886999466
  | 2 => 1894404124
  | 3 => 1910174596
  | 4 => 1985252857
  | 5 => 1987534739
  | 6 => 1994789567
  | 7 => 2000000001
  | 8 => 1590989755
  | 9 => 1696245383
  | 10 => 1858063509
  | 11 => 1987534739
  | 12 => 1836305626
  | 13 => 2000000001
  | 14 => 1658401139
  | 15 => 1987534739
  | _ => 1683800884
def page8 : Lite.Bank := ⟨words8,leftEnds8,rightEnds8⟩

def words9 : Nat → (Nat → Nat)
  | 0 => ExactEast.speed49
  | 1 => ExactSmall07.speed70
  | 2 => ExactSmall10.speed148
  | 3 => speed147
  | 4 => speed148
  | 5 => ExactPrime.speed40
  | 6 => ExactSmall10.speed150
  | 7 => ExactSmall08.speed147
  | 8 => ExactSmall09.speed126
  | 9 => ExactSmall09.speed127
  | 10 => ExactSmall09.speed129
  | 11 => speed155
  | 12 => ExactSmall07.speed73
  | 13 => ExactSmall10.speed157
  | 14 => ExactSmall07.speed74
  | 15 => speed159
  | _ => ExactEast.speed49

def leftEnds9 : Nat → Nat
  | 0 => 1651196822
  | 1 => 1654826560
  | 2 => 1655918444
  | 3 => 1655918444
  | 4 => 1658064881
  | 5 => 1658401138
  | 6 => 1666344863
  | 7 => 1676075446
  | 8 => 1676075446
  | 9 => 1679638477
  | 10 => 1679638477
  | 11 => 1680246679
  | 12 => 1680246679
  | 13 => 1680246679
  | 14 => 1683800883
  | 15 => 1683800883
  | _ => 1651196822

def rightEnds9 : Nat → Nat
  | 0 => 2000000001
  | 1 => 2000000001
  | 2 => 1715245142
  | 3 => 1836305626
  | 4 => 1836305626
  | 5 => 1987534739
  | 6 => 1718343739
  | 7 => 1985252857
  | 8 => 2000000001
  | 9 => 1753050318
  | 10 => 1994789567
  | 11 => 1767265941
  | 12 => 1985252857
  | 13 => 2000000001
  | 14 => 1735276755
  | 15 => 1773467061
  | _ => 2000000001
def page9 : Lite.Bank := ⟨words9,leftEnds9,rightEnds9⟩

def words10 : Nat → (Nat → Nat)
  | 0 => ExactSmall07.speed75
  | 1 => ExactSmall10.speed159
  | 2 => ExactPrime.speed42
  | 3 => ExactSmall09.speed135
  | 4 => ExactBroad.speed92
  | 5 => ExactSmall09.speed136
  | 6 => ExactSmall10.speed164
  | 7 => ExactSmall10.speed165
  | 8 => ExactSmall09.speed137
  | 9 => ExactSmall10.speed168
  | 10 => ExactSmall10.speed170
  | 11 => ExactBroad.speed93
  | 12 => ExactSmall09.speed138
  | 13 => ExactSmall08.speed162
  | 14 => ExactSmall08.speed163
  | 15 => ExactSmall08.speed164
  | _ => ExactSmall07.speed75

def leftEnds10 : Nat → Nat
  | 0 => 1683800883
  | 1 => 1683800883
  | 2 => 1684770294
  | 3 => 1691300327
  | 4 => 1695483395
  | 5 => 1695483395
  | 6 => 1696023819
  | 7 => 1696023819
  | 8 => 1708215443
  | 9 => 1712892290
  | 10 => 1718739623
  | 11 => 1727202623
  | 12 => 1731665078
  | 13 => 1747349107
  | 14 => 1747349107
  | 15 => 1753050317
  | _ => 1683800883

def rightEnds10 : Nat → Nat
  | 0 => 1994789567
  | 1 => 2000000001
  | 2 => 2000000001
  | 3 => 2000000001
  | 4 => 1728775273
  | 5 => 1731665079
  | 6 => 1792343940
  | 7 => 2000000001
  | 8 => 2000000001
  | 9 => 2000000001
  | 10 => 1836305626
  | 11 => 1985252857
  | 12 => 1836305626
  | 13 => 1985252857
  | 14 => 2000000001
  | 15 => 1789744512
  | _ => 1994789567
def page10 : Lite.Bank := ⟨words10,leftEnds10,rightEnds10⟩

def words11 : Nat → (Nat → Nat)
  | 0 => ExactSmall08.speed165
  | 1 => ExactCentral.speed86
  | 2 => ExactBroad.speed99
  | 3 => ExactSmall06.speed166
  | 4 => ExactSmall05.speed167
  | 5 => ExactSmall07.speed80
  | 6 => ExactSmall10.speed178
  | 7 => ExactSmall08.speed171
  | 8 => ExactSmall07.speed82
  | 9 => ExactSmall07.speed83
  | 10 => ExactSmall04.speed145
  | 11 => ExactSmall04.speed146
  | 12 => ExactBroad.speed102
  | 13 => ExactSmall09.speed150
  | 14 => ExactBroad.speed103
  | 15 => ExactSmall07.speed86
  | _ => ExactSmall08.speed165

def leftEnds11 : Nat → Nat
  | 0 => 1753050317
  | 1 => 1754203210
  | 2 => 1754203210
  | 3 => 1767265940
  | 4 => 1767265940
  | 5 => 1767265940
  | 6 => 1769886097
  | 7 => 1769886097
  | 8 => 1773467060
  | 9 => 1773467060
  | 10 => 1788079669
  | 11 => 1788079669
  | 12 => 1789744511
  | 13 => 1790759852
  | 14 => 1792343939
  | 15 => 1793506047
  | _ => 1753050317

def rightEnds11 : Nat → Nat
  | 0 => 1994789567
  | 1 => 1985252857
  | 2 => 2000000001
  | 3 => 1798674208
  | 4 => 1985252857
  | 5 => 2000000001
  | 6 => 1809004367
  | 7 => 2000000001
  | 8 => 1994789567
  | 9 => 2000000001
  | 10 => 1985252857
  | 11 => 1995301708
  | 12 => 1994789567
  | 13 => 1858063509
  | 14 => 2000000001
  | 15 => 1858063509
  | _ => 1994789567
def page11 : Lite.Bank := ⟨words11,leftEnds11,rightEnds11⟩

def words12 : Nat → (Nat → Nat)
  | 0 => speed192
  | 1 => ExactSmall08.speed179
  | 2 => speed194
  | 3 => ExactNorth.speed56
  | 4 => ExactSmall08.speed185
  | 5 => ExactBroad.speed106
  | 6 => ExactSmall07.speed89
  | 7 => speed199
  | 8 => ExactSmall07.speed90
  | 9 => ExactNorth.speed62
  | 10 => speed202
  | 11 => ExactBroad.speed111
  | 12 => ExactPrime.speed50
  | 13 => ExactUpper.speed115
  | 14 => ExactPrime.speed52
  | 15 => ExactPrime.speed54
  | _ => speed192

def leftEnds12 : Nat → Nat
  | 0 => 1794435844
  | 1 => 1794435844
  | 2 => 1802549698
  | 3 => 1802549698
  | 4 => 1809004366
  | 5 => 1809004366
  | 6 => 1818790807
  | 7 => 1828437971
  | 8 => 1829417115
  | 9 => 1829889832
  | 10 => 1837389452
  | 11 => 1837389452
  | 12 => 1849656428
  | 13 => 1856474292
  | 14 => 1859888549
  | 15 => 1907878402
  | _ => 1794435844

def rightEnds12 : Nat → Nat
  | 0 => 1837389453
  | 1 => 2000000001
  | 2 => 1828437972
  | 3 => 1994789567
  | 4 => 1829889833
  | 5 => 2000000001
  | 6 => 2000000001
  | 7 => 1832808069
  | 8 => 1858063509
  | 9 => 2000000001
  | 10 => 1861182420
  | 11 => 2000000001
  | 12 => 2000000001
  | 13 => 2000000001
  | 14 => 1994789567
  | 15 => 2000000001
  | _ => 1837389453
def page12 : Lite.Bank := ⟨words12,leftEnds12,rightEnds12⟩

def words13 : Nat → (Nat → Nat)
  | 0 => ExactSmall11.speed81
  | _ => ExactSmall11.speed81

def leftEnds13 : Nat → Nat
  | 0 => 1995301707
  | _ => 1995301707

def rightEnds13 : Nat → Nat
  | 0 => 2000000001
  | _ => 2000000001
def page13 : Lite.Bank := ⟨words13,leftEnds13,rightEnds13⟩
def bankPage : Nat → Lite.Bank
  | 0 => page0
  | 1 => page1
  | 2 => page2
  | 3 => page3
  | 4 => page4
  | 5 => page5
  | 6 => page6
  | 7 => page7
  | 8 => page8
  | 9 => page9
  | 10 => page10
  | 11 => page11
  | 12 => page12
  | 13 => page13
  | _ => page0

def bank : Lite.Bank where
  words i := (bankPage (Nat.shiftRight i 4)).words (Nat.land i 15)
  lo i := (bankPage (Nat.shiftRight i 4)).lo (Nat.land i 15)
  hi i := (bankPage (Nat.shiftRight i 4)).hi (Nat.land i 15)

end
end Thomson18.Ordered.ExactSmall12
