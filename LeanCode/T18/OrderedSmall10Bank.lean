import T18.OrderedBatch
import T18.OrderedSmall10Table03
import T18.OrderedBroadTable04
import T18.OrderedCentralTable01
import T18.OrderedEastTable00
import T18.OrderedNorthTable01
import T18.OrderedPrimeTable04
import T18.OrderedSmall03Table01
import T18.OrderedSmall05Table02
import T18.OrderedSmall07Table04
import T18.OrderedSmall08Table04
import T18.OrderedSmall09Table04
import T18.OrderedUpperTable05

namespace Thomson18.Ordered.ExactSmall10
noncomputable section
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 30000

/- Route the table byte by its upper and lower nibbles. -/

def words0 : Nat → (Nat → Nat)
  | 0 => ExactSmall03.speed0
  | 1 => ExactPrime.speed0
  | 2 => ExactPrime.speed1
  | 3 => ExactPrime.speed2
  | 4 => ExactPrime.speed3
  | 5 => ExactPrime.speed4
  | 6 => ExactUpper.speed8
  | 7 => ExactNorth.speed5
  | 8 => ExactBroad.speed9
  | 9 => ExactPrime.speed5
  | 10 => ExactSmall09.speed6
  | 11 => ExactPrime.speed6
  | 12 => ExactSmall05.speed17
  | 13 => ExactCentral.speed8
  | 14 => ExactSmall05.speed20
  | 15 => ExactCentral.speed9
  | _ => ExactSmall03.speed0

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
  | 0 => 755077793
  | 1 => 953784915
  | 2 => 978624374
  | 3 => 981786702
  | 4 => 993505037
  | 5 => 999852822
  | 6 => 1014744138
  | 7 => 1016713168
  | 8 => 1022597509
  | 9 => 1024648783
  | 10 => 1025527018
  | 11 => 1029516940
  | 12 => 1032426815
  | 13 => 1035328513
  | 14 => 1035882358
  | 15 => 1038774402
  | _ => 755077793
def page0 : Lite.Bank := ⟨words0,leftEnds0,rightEnds0⟩

def words1 : Nat → (Nat → Nat)
  | 0 => ExactSmall08.speed22
  | 1 => ExactPrime.speed7
  | 2 => ExactPrime.speed8
  | 3 => ExactUpper.speed17
  | 4 => ExactPrime.speed9
  | 5 => ExactPrime.speed10
  | 6 => ExactUpper.speed20
  | 7 => ExactPrime.speed11
  | 8 => ExactPrime.speed12
  | 9 => ExactPrime.speed13
  | 10 => ExactPrime.speed14
  | 11 => ExactPrime.speed15
  | 12 => ExactPrime.speed16
  | 13 => speed29
  | 14 => speed30
  | 15 => ExactSmall08.speed40
  | _ => ExactSmall08.speed22

def leftEnds1 : Nat → Nat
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
  | 10 => 755077792
  | 11 => 755077792
  | 12 => 948683298
  | 13 => 1025527017
  | 14 => 1035328512
  | 15 => 1035882357
  | _ => 715541752

def rightEnds1 : Nat → Nat
  | 0 => 1043889680
  | 1 => 1044098881
  | 2 => 1048808849
  | 3 => 1066632863
  | 4 => 1066726361
  | 5 => 1069535006
  | 6 => 1071403346
  | 7 => 1073802710
  | 8 => 1080301930
  | 9 => 1122497217
  | 10 => 1109117881
  | 11 => 1122497217
  | 12 => 1122497217
  | 13 => 1122497217
  | 14 => 1122497217
  | 15 => 1122497217
  | _ => 1043889680
def page1 : Lite.Bank := ⟨words1,leftEnds1,rightEnds1⟩

def words2 : Nat → (Nat → Nat)
  | 0 => ExactNorth.speed20
  | 1 => ExactUpper.speed33
  | 2 => ExactSmall05.speed57
  | 3 => ExactPrime.speed18
  | 4 => speed36
  | 5 => speed37
  | 6 => ExactSmall07.speed20
  | 7 => ExactSmall07.speed21
  | 8 => speed40
  | 9 => speed41
  | 10 => ExactEast.speed23
  | 11 => ExactBroad.speed32
  | 12 => ExactPrime.speed19
  | 13 => ExactUpper.speed37
  | 14 => ExactPrime.speed20
  | 15 => ExactUpper.speed39
  | _ => ExactNorth.speed20

def leftEnds2 : Nat → Nat
  | 0 => 1122497216
  | 1 => 1122497216
  | 2 => 1122497216
  | 3 => 1122497216
  | 4 => 1122497216
  | 5 => 1122497216
  | 6 => 1122497216
  | 7 => 1140175425
  | 8 => 1140175425
  | 9 => 1140175425
  | 10 => 1140175425
  | 11 => 1140175425
  | 12 => 1140175425
  | 13 => 1140175425
  | 14 => 1140175425
  | 15 => 1140175425
  | _ => 1122497216

def rightEnds2 : Nat → Nat
  | 0 => 1342517264
  | 1 => 1363947434
  | 2 => 1432603436
  | 3 => 1480938606
  | 4 => 1603855543
  | 5 => 1658064882
  | 6 => 1836305626
  | 7 => 1147714424
  | 8 => 1158475677
  | 9 => 1294088075
  | 10 => 1371130921
  | 11 => 1474568616
  | 12 => 1480938606
  | 13 => 1508758630
  | 14 => 1514324653
  | 15 => 1520913920
  | _ => 1342517264
def page2 : Lite.Bank := ⟨words2,leftEnds2,rightEnds2⟩

def words3 : Nat → (Nat → Nat)
  | 0 => ExactUpper.speed40
  | 1 => ExactSmall08.speed58
  | 2 => ExactPrime.speed21
  | 3 => ExactSmall07.speed29
  | 4 => ExactSmall09.speed40
  | 5 => ExactUpper.speed42
  | 6 => ExactSmall07.speed31
  | 7 => ExactSmall09.speed43
  | 8 => speed56
  | 9 => ExactSmall07.speed32
  | 10 => speed58
  | 11 => speed59
  | 12 => speed60
  | 13 => ExactSmall07.speed33
  | 14 => speed62
  | 15 => ExactSmall07.speed34
  | _ => ExactUpper.speed40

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
  | 10 => 1140175425
  | 11 => 1140175425
  | 12 => 1140175425
  | 13 => 1140175425
  | 14 => 1140175425
  | 15 => 1140175425
  | _ => 1140175425

def rightEnds3 : Nat → Nat
  | 0 => 1527474764
  | 1 => 1561787167
  | 2 => 1586583877
  | 3 => 1603855543
  | 4 => 1611320143
  | 5 => 1655918445
  | 6 => 1658064882
  | 7 => 1663484041
  | 8 => 1692113589
  | 9 => 1695483396
  | 10 => 1715245142
  | 11 => 1718343739
  | 12 => 1728775273
  | 13 => 1734018699
  | 14 => 1742073721
  | 15 => 1827487514
  | _ => 1527474764
def page3 : Lite.Bank := ⟨words3,leftEnds3,rightEnds3⟩

def words4 : Nat → (Nat → Nat)
  | 0 => ExactSmall09.speed49
  | 1 => ExactSmall07.speed35
  | 2 => ExactPrime.speed22
  | 3 => ExactBroad.speed41
  | 4 => ExactSmall07.speed38
  | 5 => ExactSmall09.speed55
  | 6 => ExactSmall09.speed56
  | 7 => ExactPrime.speed23
  | 8 => speed72
  | 9 => speed73
  | 10 => speed74
  | 11 => ExactSmall07.speed39
  | 12 => speed76
  | 13 => ExactSmall07.speed40
  | 14 => ExactSmall07.speed41
  | 15 => ExactPrime.speed24
  | _ => ExactSmall09.speed49

def leftEnds4 : Nat → Nat
  | 0 => 1140175425
  | 1 => 1140175425
  | 2 => 1147714423
  | 3 => 1147714423
  | 4 => 1147714423
  | 5 => 1147714423
  | 6 => 1147714423
  | 7 => 1209159168
  | 8 => 1224744871
  | 9 => 1224744871
  | 10 => 1224744871
  | 11 => 1224744871
  | 12 => 1224744871
  | 13 => 1224744871
  | 14 => 1224744871
  | 15 => 1241799458
  | _ => 1140175425

def rightEnds4 : Nat → Nat
  | 0 => 1829417116
  | 1 => 1836305626
  | 2 => 1586583877
  | 3 => 1617791210
  | 4 => 1692113589
  | 5 => 1696245383
  | 6 => 1836305626
  | 7 => 1655918445
  | 8 => 1296464751
  | 9 => 1391677759
  | 10 => 1465184966
  | 11 => 1734018699
  | 12 => 1756935073
  | 13 => 1829417116
  | 14 => 1858063509
  | 15 => 1655918445
  | _ => 1829417116
def page4 : Lite.Bank := ⟨words4,leftEnds4,rightEnds4⟩

def words5 : Nat → (Nat → Nat)
  | 0 => ExactPrime.speed25
  | 1 => ExactUpper.speed50
  | 2 => ExactSmall08.speed80
  | 3 => ExactSmall09.speed68
  | 4 => ExactSmall08.speed82
  | 5 => ExactPrime.speed26
  | 6 => ExactSmall07.speed45
  | 7 => ExactSmall08.speed86
  | 8 => speed88
  | 9 => speed89
  | 10 => speed90
  | 11 => ExactPrime.speed27
  | 12 => ExactPrime.speed28
  | 13 => ExactBroad.speed56
  | 14 => ExactBroad.speed57
  | 15 => ExactUpper.speed55
  | _ => ExactPrime.speed25

def leftEnds5 : Nat → Nat
  | 0 => 1241799458
  | 1 => 1241799458
  | 2 => 1241799458
  | 3 => 1241799458
  | 4 => 1254058987
  | 5 => 1255669225
  | 6 => 1255669225
  | 7 => 1269181172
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
  | 0 => 1685842785
  | 1 => 1715245142
  | 2 => 1718739624
  | 3 => 1836305626
  | 4 => 1695483396
  | 5 => 1666344864
  | 6 => 1718343739
  | 7 => 1734018699
  | 8 => 1294088075
  | 9 => 1728775273
  | 10 => 1836305626
  | 11 => 1695483396
  | 12 => 1713086088
  | 13 => 1728775273
  | 14 => 1731665079
  | 15 => 1734550070
  | _ => 1685842785
def page5 : Lite.Bank := ⟨words5,leftEnds5,rightEnds5⟩

def words6 : Nat → (Nat → Nat)
  | 0 => ExactUpper.speed56
  | 1 => ExactSmall08.speed94
  | 2 => ExactUpper.speed58
  | 3 => ExactSmall09.speed79
  | 4 => ExactSmall07.speed48
  | 5 => ExactBroad.speed63
  | 6 => ExactUpper.speed59
  | 7 => ExactPrime.speed29
  | 8 => ExactSmall08.speed103
  | 9 => ExactSmall05.speed111
  | 10 => ExactPrime.speed31
  | 11 => ExactPrime.speed32
  | 12 => ExactNorth.speed39
  | 13 => ExactUpper.speed64
  | 14 => ExactSmall05.speed117
  | 15 => ExactSmall08.speed111
  | _ => ExactUpper.speed56

def leftEnds6 : Nat → Nat
  | 0 => 1294088074
  | 1 => 1294088074
  | 2 => 1294088074
  | 3 => 1294088074
  | 4 => 1294088074
  | 5 => 1298776673
  | 6 => 1309511683
  | 7 => 1314085555
  | 8 => 1338942487
  | 9 => 1344160326
  | 10 => 1344180362
  | 11 => 1344180362
  | 12 => 1344180362
  | 13 => 1344180362
  | 14 => 1344180362
  | 15 => 1359693709
  | _ => 1294088074

def rightEnds6 : Nat → Nat
  | 0 => 1740305705
  | 1 => 1767106094
  | 2 => 1793506048
  | 3 => 1836305626
  | 4 => 1858063509
  | 5 => 1734018699
  | 6 => 1734018699
  | 7 => 1734018699
  | 8 => 1829417116
  | 9 => 1829417116
  | 10 => 1734018699
  | 11 => 1756935073
  | 12 => 1790759853
  | 13 => 1800783399
  | 14 => 1858063509
  | 15 => 1829417116
  | _ => 1740305705
def page6 : Lite.Bank := ⟨words6,leftEnds6,rightEnds6⟩

def words7 : Nat → (Nat → Nat)
  | 0 => ExactSmall09.speed93
  | 1 => ExactUpper.speed65
  | 2 => speed114
  | 3 => ExactUpper.speed66
  | 4 => ExactUpper.speed68
  | 5 => ExactPrime.speed33
  | 6 => speed118
  | 7 => ExactPrime.speed34
  | 8 => ExactBroad.speed77
  | 9 => ExactUpper.speed71
  | 10 => ExactNorth.speed43
  | 11 => speed123
  | 12 => ExactSmall09.speed107
  | 13 => speed125
  | 14 => ExactSmall07.speed61
  | 15 => speed127
  | _ => ExactSmall09.speed93

def leftEnds7 : Nat → Nat
  | 0 => 1387359716
  | 1 => 1391677758
  | 2 => 1391677758
  | 3 => 1395982444
  | 4 => 1412362200
  | 5 => 1430652642
  | 6 => 1458867484
  | 7 => 1465184965
  | 8 => 1465184965
  | 9 => 1465706087
  | 10 => 1529802057
  | 11 => 1531397777
  | 12 => 1536229149
  | 13 => 1536229149
  | 14 => 1536229149
  | 15 => 1536229149
  | _ => 1387359716

def rightEnds7 : Nat → Nat
  | 0 => 1829417116
  | 1 => 1829417116
  | 2 => 1858063509
  | 3 => 1829417116
  | 4 => 1829417116
  | 5 => 1829417116
  | 6 => 1529802058
  | 7 => 1829417116
  | 8 => 1858063509
  | 9 => 1858063509
  | 10 => 1858063509
  | 11 => 1658064882
  | 12 => 1645081864
  | 13 => 1651196823
  | 14 => 1654826561
  | 15 => 1676075447
  | _ => 1829417116
def page7 : Lite.Bank := ⟨words7,leftEnds7,rightEnds7⟩

def words8 : Nat → (Nat → Nat)
  | 0 => ExactPrime.speed35
  | 1 => ExactPrime.speed36
  | 2 => ExactPrime.speed37
  | 3 => ExactUpper.speed76
  | 4 => ExactSmall05.speed140
  | 5 => ExactSmall08.speed136
  | 6 => ExactUpper.speed78
  | 7 => ExactSmall09.speed110
  | 8 => ExactUpper.speed79
  | 9 => ExactSmall09.speed112
  | 10 => ExactSmall05.speed144
  | 11 => ExactPrime.speed38
  | 12 => speed140
  | 13 => ExactUpper.speed84
  | 14 => ExactNorth.speed49
  | 15 => ExactPrime.speed39
  | _ => ExactPrime.speed35

def leftEnds8 : Nat → Nat
  | 0 => 1536229149
  | 1 => 1536229149
  | 2 => 1536229149
  | 3 => 1536229149
  | 4 => 1536229149
  | 5 => 1536229149
  | 6 => 1536229149
  | 7 => 1536229149
  | 8 => 1536229149
  | 9 => 1536229149
  | 10 => 1536229149
  | 11 => 1565980311
  | 12 => 1590989754
  | 13 => 1605132687
  | 14 => 1624330922
  | 15 => 1627972461
  | _ => 1536229149

def rightEnds8 : Nat → Nat
  | 0 => 1829417116
  | 1 => 1856547060
  | 2 => 1869964434
  | 3 => 1883817132
  | 4 => 1886999466
  | 5 => 1910174596
  | 6 => 1936173284
  | 7 => 1985252857
  | 8 => 1987534739
  | 9 => 1994789567
  | 10 => 2000000001
  | 11 => 1858063509
  | 12 => 1692113589
  | 13 => 2000000001
  | 14 => 2000000001
  | 15 => 1987534739
  | _ => 1829417116
def page8 : Lite.Bank := ⟨words8,leftEnds8,rightEnds8⟩

def words9 : Nat → (Nat → Nat)
  | 0 => speed144
  | 1 => ExactSmall07.speed69
  | 2 => speed146
  | 3 => ExactSmall07.speed70
  | 4 => speed148
  | 5 => ExactPrime.speed40
  | 6 => speed150
  | 7 => ExactPrime.speed41
  | 8 => speed152
  | 9 => ExactSmall08.speed147
  | 10 => ExactSmall09.speed126
  | 11 => ExactSmall09.speed129
  | 12 => ExactSmall07.speed73
  | 13 => speed157
  | 14 => ExactSmall07.speed75
  | 15 => speed159
  | _ => speed144

def leftEnds9 : Nat → Nat
  | 0 => 1645081863
  | 1 => 1645081863
  | 2 => 1654826560
  | 3 => 1654826560
  | 4 => 1655918444
  | 5 => 1658401138
  | 6 => 1666344863
  | 7 => 1666868604
  | 8 => 1676075446
  | 9 => 1676075446
  | 10 => 1676075446
  | 11 => 1679638477
  | 12 => 1680246679
  | 13 => 1680246679
  | 14 => 1683800883
  | 15 => 1683800883
  | _ => 1645081863

def rightEnds9 : Nat → Nat
  | 0 => 1658401139
  | 1 => 1987534739
  | 2 => 1684770295
  | 3 => 2000000001
  | 4 => 1715245142
  | 5 => 1987534739
  | 6 => 1718343739
  | 7 => 2000000001
  | 8 => 1727202624
  | 9 => 1985252857
  | 10 => 2000000001
  | 11 => 1994789567
  | 12 => 1985252857
  | 13 => 2000000001
  | 14 => 1994789567
  | 15 => 2000000001
  | _ => 1658401139
def page9 : Lite.Bank := ⟨words9,leftEnds9,rightEnds9⟩

def words10 : Nat → (Nat → Nat)
  | 0 => ExactPrime.speed42
  | 1 => ExactSmall09.speed135
  | 2 => speed162
  | 3 => ExactBroad.speed92
  | 4 => speed164
  | 5 => speed165
  | 6 => ExactSmall09.speed137
  | 7 => speed167
  | 8 => speed168
  | 9 => speed169
  | 10 => speed170
  | 11 => ExactSmall08.speed155
  | 12 => ExactUpper.speed92
  | 13 => speed173
  | 14 => ExactSmall08.speed162
  | 15 => ExactSmall08.speed163
  | _ => ExactPrime.speed42

def leftEnds10 : Nat → Nat
  | 0 => 1684770294
  | 1 => 1691300327
  | 2 => 1692113588
  | 3 => 1695483395
  | 4 => 1696023819
  | 5 => 1696023819
  | 6 => 1708215443
  | 7 => 1712892290
  | 8 => 1712892290
  | 9 => 1718343738
  | 10 => 1718739623
  | 11 => 1728775272
  | 12 => 1730672962
  | 13 => 1734018698
  | 14 => 1747349107
  | 15 => 1747349107
  | _ => 1684770294

def rightEnds10 : Nat → Nat
  | 0 => 2000000001
  | 1 => 2000000001
  | 2 => 1836305626
  | 3 => 1728775273
  | 4 => 1792343940
  | 5 => 2000000001
  | 6 => 2000000001
  | 7 => 1818790808
  | 8 => 2000000001
  | 9 => 1836305626
  | 10 => 1836305626
  | 11 => 1836305626
  | 12 => 1985252857
  | 13 => 1756935073
  | 14 => 1985252857
  | 15 => 2000000001
  | _ => 2000000001
def page10 : Lite.Bank := ⟨words10,leftEnds10,rightEnds10⟩

def words11 : Nat → (Nat → Nat)
  | 0 => ExactSmall08.speed165
  | 1 => ExactSmall05.speed167
  | 2 => speed178
  | 3 => ExactSmall08.speed171
  | 4 => ExactUpper.speed96
  | 5 => ExactSmall07.speed82
  | 6 => ExactUpper.speed97
  | 7 => ExactUpper.speed98
  | 8 => ExactUpper.speed99
  | 9 => ExactBroad.speed103
  | 10 => ExactSmall08.speed179
  | 11 => ExactUpper.speed102
  | 12 => ExactNorth.speed55
  | 13 => ExactPrime.speed43
  | 14 => ExactNorth.speed58
  | 15 => speed191
  | _ => ExactSmall08.speed165

def leftEnds11 : Nat → Nat
  | 0 => 1753050317
  | 1 => 1767265940
  | 2 => 1769886097
  | 3 => 1769886097
  | 4 => 1770092908
  | 5 => 1773467060
  | 6 => 1773479321
  | 7 => 1775721097
  | 8 => 1779658792
  | 9 => 1792343939
  | 10 => 1794435844
  | 11 => 1798674207
  | 12 => 1800341329
  | 13 => 1807547759
  | 14 => 1810299813
  | 15 => 1817466757
  | _ => 1753050317

def rightEnds11 : Nat → Nat
  | 0 => 1994789567
  | 1 => 1985252857
  | 2 => 1809004367
  | 3 => 2000000001
  | 4 => 1985252857
  | 5 => 1994789567
  | 6 => 1985252857
  | 7 => 1994789567
  | 8 => 1994789567
  | 9 => 2000000001
  | 10 => 2000000001
  | 11 => 1985252857
  | 12 => 1985252857
  | 13 => 1985252857
  | 14 => 1994789567
  | 15 => 1827566689
  | _ => 1994789567
def page11 : Lite.Bank := ⟨words11,leftEnds11,rightEnds11⟩

def words12 : Nat → (Nat → Nat)
  | 0 => ExactSmall07.speed89
  | 1 => ExactPrime.speed45
  | 2 => ExactPrime.speed46
  | 3 => ExactSmall07.speed90
  | 4 => ExactNorth.speed62
  | 5 => ExactPrime.speed48
  | 6 => ExactPrime.speed49
  | 7 => ExactPrime.speed50
  | 8 => ExactUpper.speed114
  | 9 => ExactUpper.speed115
  | 10 => ExactPrime.speed51
  | 11 => ExactPrime.speed52
  | 12 => ExactPrime.speed53
  | 13 => speed205
  | 14 => ExactUpper.speed120
  | 15 => ExactPrime.speed54
  | _ => ExactSmall07.speed89

def leftEnds12 : Nat → Nat
  | 0 => 1818790807
  | 1 => 1823521018
  | 2 => 1825713258
  | 3 => 1829417115
  | 4 => 1829889832
  | 5 => 1833353598
  | 6 => 1849656428
  | 7 => 1849656428
  | 8 => 1853779058
  | 9 => 1856474292
  | 10 => 1858627665
  | 11 => 1859888549
  | 12 => 1877364322
  | 13 => 1886999465
  | 14 => 1888915032
  | 15 => 1907878402
  | _ => 1818790807

def rightEnds12 : Nat → Nat
  | 0 => 2000000001
  | 1 => 1985252857
  | 2 => 1985252857
  | 3 => 1858063509
  | 4 => 2000000001
  | 5 => 1994789567
  | 6 => 1985252857
  | 7 => 2000000001
  | 8 => 2000000001
  | 9 => 2000000001
  | 10 => 2000000001
  | 11 => 1994789567
  | 12 => 2000000001
  | 13 => 2000000001
  | 14 => 2000000001
  | 15 => 2000000001
  | _ => 2000000001
def page12 : Lite.Bank := ⟨words12,leftEnds12,rightEnds12⟩

def words13 : Nat → (Nat → Nat)
  | 0 => speed208
  | 1 => ExactSmall07.speed93
  | _ => speed208

def leftEnds13 : Nat → Nat
  | 0 => 1936173283
  | 1 => 1994789566
  | _ => 1936173283

def rightEnds13 : Nat → Nat
  | 0 => 2000000001
  | 1 => 2000000001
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
end Thomson18.Ordered.ExactSmall10
