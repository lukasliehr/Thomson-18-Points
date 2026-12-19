import T18.OrderedBatch
import T18.OrderedSmall13Table02
import T18.OrderedBroadTable04
import T18.OrderedCentralTable01
import T18.OrderedEastTable00
import T18.OrderedNorthTable01
import T18.OrderedPrimeTable04
import T18.OrderedSmall05Table02
import T18.OrderedSmall07Table04
import T18.OrderedSmall08Table04
import T18.OrderedSmall09Table04
import T18.OrderedSmall10Table03
import T18.OrderedUpperTable05

namespace Thomson18.Ordered.ExactSmall13
noncomputable section
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 30000

/- Route the table byte by its upper and lower nibbles. -/

def words0 : Nat → (Nat → Nat)
  | 0 => ExactPrime.speed0
  | 1 => ExactPrime.speed1
  | 2 => ExactPrime.speed2
  | 3 => ExactPrime.speed3
  | 4 => ExactUpper.speed8
  | 5 => ExactNorth.speed5
  | 6 => ExactBroad.speed9
  | 7 => ExactPrime.speed5
  | 8 => ExactSmall09.speed6
  | 9 => ExactPrime.speed6
  | 10 => ExactSmall05.speed17
  | 11 => ExactCentral.speed8
  | 12 => ExactSmall05.speed20
  | 13 => ExactCentral.speed9
  | 14 => ExactSmall08.speed22
  | 15 => ExactPrime.speed7
  | _ => ExactPrime.speed0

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
  | 0 => 953784915
  | 1 => 978624374
  | 2 => 981786702
  | 3 => 993505037
  | 4 => 1014744138
  | 5 => 1016713168
  | 6 => 1022597509
  | 7 => 1024648783
  | 8 => 1025527018
  | 9 => 1029516940
  | 10 => 1032426815
  | 11 => 1035328513
  | 12 => 1035882358
  | 13 => 1038774402
  | 14 => 1043889680
  | 15 => 1044098881
  | _ => 953784915
def page0 : Lite.Bank := ⟨words0,leftEnds0,rightEnds0⟩

def words1 : Nat → (Nat → Nat)
  | 0 => ExactPrime.speed8
  | 1 => ExactUpper.speed17
  | 2 => ExactPrime.speed9
  | 3 => ExactPrime.speed10
  | 4 => ExactUpper.speed20
  | 5 => ExactPrime.speed11
  | 6 => ExactPrime.speed13
  | 7 => ExactPrime.speed15
  | 8 => ExactPrime.speed16
  | 9 => ExactUpper.speed33
  | 10 => ExactSmall05.speed57
  | 11 => ExactPrime.speed18
  | 12 => ExactSmall10.speed36
  | 13 => ExactSmall10.speed37
  | 14 => ExactSmall07.speed20
  | 15 => speed31
  | _ => ExactPrime.speed8

def leftEnds1 : Nat → Nat
  | 0 => 715541752
  | 1 => 715541752
  | 2 => 715541752
  | 3 => 715541752
  | 4 => 715541752
  | 5 => 715541752
  | 6 => 715541752
  | 7 => 755077792
  | 8 => 948683298
  | 9 => 1122497216
  | 10 => 1122497216
  | 11 => 1122497216
  | 12 => 1122497216
  | 13 => 1122497216
  | 14 => 1122497216
  | 15 => 1140175425
  | _ => 715541752

def rightEnds1 : Nat → Nat
  | 0 => 1048808849
  | 1 => 1066632863
  | 2 => 1066726361
  | 3 => 1069535006
  | 4 => 1071403346
  | 5 => 1073802710
  | 6 => 1122497217
  | 7 => 1122497217
  | 8 => 1122497217
  | 9 => 1363947434
  | 10 => 1432603436
  | 11 => 1480938606
  | 12 => 1603855543
  | 13 => 1658064882
  | 14 => 1836305626
  | 15 => 1338942488
  | _ => 1048808849
def page1 : Lite.Bank := ⟨words1,leftEnds1,rightEnds1⟩

def words2 : Nat → (Nat → Nat)
  | 0 => ExactEast.speed23
  | 1 => ExactBroad.speed32
  | 2 => ExactPrime.speed19
  | 3 => ExactUpper.speed37
  | 4 => ExactPrime.speed20
  | 5 => ExactUpper.speed39
  | 6 => ExactUpper.speed40
  | 7 => ExactSmall07.speed26
  | 8 => ExactSmall08.speed58
  | 9 => ExactPrime.speed21
  | 10 => ExactSmall07.speed28
  | 11 => ExactSmall07.speed29
  | 12 => ExactSmall09.speed40
  | 13 => ExactUpper.speed42
  | 14 => ExactSmall07.speed31
  | 15 => ExactSmall09.speed43
  | _ => ExactEast.speed23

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
  | 0 => 1371130921
  | 1 => 1474568616
  | 2 => 1480938606
  | 3 => 1508758630
  | 4 => 1514324653
  | 5 => 1520913920
  | 6 => 1527474764
  | 7 => 1531397778
  | 8 => 1561787167
  | 9 => 1586583877
  | 10 => 1590989755
  | 11 => 1603855543
  | 12 => 1611320143
  | 13 => 1655918445
  | 14 => 1658064882
  | 15 => 1663484041
  | _ => 1371130921
def page2 : Lite.Bank := ⟨words2,leftEnds2,rightEnds2⟩

def words3 : Nat → (Nat → Nat)
  | 0 => ExactSmall10.speed56
  | 1 => ExactSmall07.speed32
  | 2 => ExactSmall10.speed58
  | 3 => ExactSmall10.speed59
  | 4 => ExactSmall10.speed60
  | 5 => ExactSmall07.speed33
  | 6 => ExactSmall10.speed62
  | 7 => ExactSmall07.speed34
  | 8 => ExactSmall09.speed49
  | 9 => ExactSmall07.speed35
  | 10 => ExactPrime.speed22
  | 11 => ExactSmall07.speed37
  | 12 => ExactBroad.speed41
  | 13 => ExactSmall07.speed38
  | 14 => ExactSmall09.speed55
  | 15 => ExactSmall09.speed56
  | _ => ExactSmall10.speed56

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
  | 0 => 1692113589
  | 1 => 1695483396
  | 2 => 1715245142
  | 3 => 1718343739
  | 4 => 1728775273
  | 5 => 1734018699
  | 6 => 1742073721
  | 7 => 1827487514
  | 8 => 1829417116
  | 9 => 1836305626
  | 10 => 1586583877
  | 11 => 1590989755
  | 12 => 1617791210
  | 13 => 1692113589
  | 14 => 1696245383
  | 15 => 1836305626
  | _ => 1692113589
def page3 : Lite.Bank := ⟨words3,leftEnds3,rightEnds3⟩

def words4 : Nat → (Nat → Nat)
  | 0 => ExactPrime.speed23
  | 1 => speed65
  | 2 => speed66
  | 3 => speed67
  | 4 => ExactSmall07.speed39
  | 5 => ExactSmall10.speed76
  | 6 => ExactSmall07.speed40
  | 7 => ExactSmall07.speed41
  | 8 => ExactPrime.speed24
  | 9 => ExactPrime.speed25
  | 10 => ExactUpper.speed50
  | 11 => ExactSmall08.speed80
  | 12 => ExactSmall09.speed68
  | 13 => ExactSmall08.speed82
  | 14 => ExactPrime.speed26
  | 15 => ExactSmall07.speed45
  | _ => ExactPrime.speed23

def leftEnds4 : Nat → Nat
  | 0 => 1209159168
  | 1 => 1224744871
  | 2 => 1224744871
  | 3 => 1224744871
  | 4 => 1224744871
  | 5 => 1224744871
  | 6 => 1224744871
  | 7 => 1224744871
  | 8 => 1241799458
  | 9 => 1241799458
  | 10 => 1241799458
  | 11 => 1241799458
  | 12 => 1241799458
  | 13 => 1254058987
  | 14 => 1255669225
  | 15 => 1255669225
  | _ => 1209159168

def rightEnds4 : Nat → Nat
  | 0 => 1655918445
  | 1 => 1322409538
  | 2 => 1387359717
  | 3 => 1458867485
  | 4 => 1734018699
  | 5 => 1756935073
  | 6 => 1829417116
  | 7 => 1858063509
  | 8 => 1655918445
  | 9 => 1685842785
  | 10 => 1715245142
  | 11 => 1718739624
  | 12 => 1836305626
  | 13 => 1695483396
  | 14 => 1666344864
  | 15 => 1718343739
  | _ => 1655918445
def page4 : Lite.Bank := ⟨words4,leftEnds4,rightEnds4⟩

def words5 : Nat → (Nat → Nat)
  | 0 => ExactBroad.speed53
  | 1 => ExactSmall08.speed86
  | 2 => ExactSmall10.speed89
  | 3 => ExactSmall10.speed90
  | 4 => ExactPrime.speed27
  | 5 => ExactBroad.speed56
  | 6 => ExactBroad.speed57
  | 7 => ExactUpper.speed55
  | 8 => ExactUpper.speed56
  | 9 => ExactNorth.speed35
  | 10 => ExactSmall08.speed94
  | 11 => ExactUpper.speed58
  | 12 => ExactSmall09.speed79
  | 13 => ExactSmall07.speed48
  | 14 => ExactBroad.speed63
  | 15 => ExactUpper.speed59
  | _ => ExactBroad.speed53

def leftEnds5 : Nat → Nat
  | 0 => 1262800041
  | 1 => 1269181172
  | 2 => 1280884047
  | 3 => 1280884047
  | 4 => 1294088074
  | 5 => 1294088074
  | 6 => 1294088074
  | 7 => 1294088074
  | 8 => 1294088074
  | 9 => 1294088074
  | 10 => 1294088074
  | 11 => 1294088074
  | 12 => 1294088074
  | 13 => 1294088074
  | 14 => 1298776673
  | 15 => 1309511683
  | _ => 1262800041

def rightEnds5 : Nat → Nat
  | 0 => 1695483396
  | 1 => 1734018699
  | 2 => 1728775273
  | 3 => 1836305626
  | 4 => 1695483396
  | 5 => 1728775273
  | 6 => 1731665079
  | 7 => 1734550070
  | 8 => 1740305705
  | 9 => 1753471969
  | 10 => 1767106094
  | 11 => 1793506048
  | 12 => 1836305626
  | 13 => 1858063509
  | 14 => 1734018699
  | 15 => 1734018699
  | _ => 1695483396
def page5 : Lite.Bank := ⟨words5,leftEnds5,rightEnds5⟩

def words6 : Nat → (Nat → Nat)
  | 0 => ExactPrime.speed29
  | 1 => ExactSmall08.speed103
  | 2 => ExactSmall05.speed111
  | 3 => ExactPrime.speed31
  | 4 => ExactPrime.speed32
  | 5 => ExactNorth.speed39
  | 6 => ExactUpper.speed64
  | 7 => ExactSmall05.speed117
  | 8 => ExactSmall08.speed111
  | 9 => ExactSmall09.speed93
  | 10 => speed106
  | 11 => ExactUpper.speed65
  | 12 => ExactSmall10.speed114
  | 13 => ExactUpper.speed66
  | 14 => ExactUpper.speed68
  | 15 => ExactPrime.speed33
  | _ => ExactPrime.speed29

def leftEnds6 : Nat → Nat
  | 0 => 1314085555
  | 1 => 1338942487
  | 2 => 1344160326
  | 3 => 1344180362
  | 4 => 1344180362
  | 5 => 1344180362
  | 6 => 1344180362
  | 7 => 1344180362
  | 8 => 1359693709
  | 9 => 1387359716
  | 10 => 1391677758
  | 11 => 1391677758
  | 12 => 1391677758
  | 13 => 1395982444
  | 14 => 1412362200
  | 15 => 1430652642
  | _ => 1314085555

def rightEnds6 : Nat → Nat
  | 0 => 1734018699
  | 1 => 1829417116
  | 2 => 1829417116
  | 3 => 1734018699
  | 4 => 1756935073
  | 5 => 1790759853
  | 6 => 1800783399
  | 7 => 1858063509
  | 8 => 1829417116
  | 9 => 1829417116
  | 10 => 1395265919
  | 11 => 1829417116
  | 12 => 1858063509
  | 13 => 1829417116
  | 14 => 1829417116
  | 15 => 1829417116
  | _ => 1734018699
def page6 : Lite.Bank := ⟨words6,leftEnds6,rightEnds6⟩

def words7 : Nat → (Nat → Nat)
  | 0 => ExactSmall09.speed97
  | 1 => ExactPrime.speed34
  | 2 => ExactBroad.speed77
  | 3 => ExactUpper.speed71
  | 4 => speed116
  | 5 => ExactNorth.speed43
  | 6 => speed118
  | 7 => speed119
  | 8 => speed120
  | 9 => speed121
  | 10 => speed122
  | 11 => ExactPrime.speed35
  | 12 => ExactUpper.speed76
  | 13 => ExactSmall05.speed140
  | 14 => ExactUpper.speed77
  | 15 => ExactSmall08.speed136
  | _ => ExactSmall09.speed97

def leftEnds7 : Nat → Nat
  | 0 => 1458867484
  | 1 => 1465184965
  | 2 => 1465184965
  | 3 => 1465706087
  | 4 => 1480938605
  | 5 => 1529802057
  | 6 => 1536229149
  | 7 => 1536229149
  | 8 => 1536229149
  | 9 => 1536229149
  | 10 => 1536229149
  | 11 => 1536229149
  | 12 => 1536229149
  | 13 => 1536229149
  | 14 => 1536229149
  | 15 => 1536229149
  | _ => 1458867484

def rightEnds7 : Nat → Nat
  | 0 => 1858063509
  | 1 => 1829417116
  | 2 => 1858063509
  | 3 => 1858063509
  | 4 => 1531397778
  | 5 => 1858063509
  | 6 => 1679638478
  | 7 => 1691300328
  | 8 => 1696023820
  | 9 => 1708215444
  | 10 => 1712892291
  | 11 => 1829417116
  | 12 => 1883817132
  | 13 => 1886999466
  | 14 => 1894404124
  | 15 => 1910174596
  | _ => 1858063509
def page7 : Lite.Bank := ⟨words7,leftEnds7,rightEnds7⟩

def words8 : Nat → (Nat → Nat)
  | 0 => ExactUpper.speed78
  | 1 => ExactSmall09.speed110
  | 2 => ExactUpper.speed79
  | 3 => ExactSmall09.speed112
  | 4 => ExactSmall05.speed144
  | 5 => ExactUpper.speed84
  | 6 => speed134
  | 7 => ExactNorth.speed49
  | 8 => ExactSmall07.speed69
  | 9 => ExactSmall07.speed70
  | 10 => ExactPrime.speed40
  | 11 => speed139
  | 12 => speed140
  | 13 => speed141
  | 14 => ExactSmall08.speed147
  | 15 => ExactSmall09.speed126
  | _ => ExactUpper.speed78

def leftEnds8 : Nat → Nat
  | 0 => 1536229149
  | 1 => 1536229149
  | 2 => 1536229149
  | 3 => 1536229149
  | 4 => 1536229149
  | 5 => 1605132687
  | 6 => 1611320142
  | 7 => 1624330922
  | 8 => 1645081863
  | 9 => 1654826560
  | 10 => 1658401138
  | 11 => 1663484040
  | 12 => 1666344863
  | 13 => 1676075446
  | 14 => 1676075446
  | 15 => 1676075446
  | _ => 1536229149

def rightEnds8 : Nat → Nat
  | 0 => 1936173284
  | 1 => 1985252857
  | 2 => 1987534739
  | 3 => 1994789567
  | 4 => 2000000001
  | 5 => 2000000001
  | 6 => 1836305626
  | 7 => 2000000001
  | 8 => 1987534739
  | 9 => 2000000001
  | 10 => 1987534739
  | 11 => 1836305626
  | 12 => 1827487514
  | 13 => 1747349108
  | 14 => 1985252857
  | 15 => 2000000001
  | _ => 1936173284
def page8 : Lite.Bank := ⟨words8,leftEnds8,rightEnds8⟩

def words9 : Nat → (Nat → Nat)
  | 0 => ExactSmall09.speed129
  | 1 => ExactSmall07.speed73
  | 2 => ExactSmall10.speed157
  | 3 => ExactSmall07.speed75
  | 4 => ExactSmall10.speed159
  | 5 => ExactPrime.speed42
  | 6 => speed150
  | 7 => ExactSmall09.speed135
  | 8 => ExactSmall10.speed165
  | 9 => speed153
  | 10 => speed154
  | 11 => ExactSmall09.speed137
  | 12 => ExactSmall10.speed168
  | 13 => ExactUpper.speed92
  | 14 => speed158
  | 15 => speed159
  | _ => ExactSmall09.speed129

def leftEnds9 : Nat → Nat
  | 0 => 1679638477
  | 1 => 1680246679
  | 2 => 1680246679
  | 3 => 1683800883
  | 4 => 1683800883
  | 5 => 1684770294
  | 6 => 1691300327
  | 7 => 1691300327
  | 8 => 1696023819
  | 9 => 1696245382
  | 10 => 1708215443
  | 11 => 1708215443
  | 12 => 1712892290
  | 13 => 1730672962
  | 14 => 1734018698
  | 15 => 1734018698
  | _ => 1679638477

def rightEnds9 : Nat → Nat
  | 0 => 1994789567
  | 1 => 1985252857
  | 2 => 2000000001
  | 3 => 1994789567
  | 4 => 2000000001
  | 5 => 2000000001
  | 6 => 1769886098
  | 7 => 2000000001
  | 8 => 2000000001
  | 9 => 1836305626
  | 10 => 1794435845
  | 11 => 2000000001
  | 12 => 2000000001
  | 13 => 1985252857
  | 14 => 1742073721
  | 15 => 1836305626
  | _ => 1994789567
def page9 : Lite.Bank := ⟨words9,leftEnds9,rightEnds9⟩

def words10 : Nat → (Nat → Nat)
  | 0 => speed160
  | 1 => speed161
  | 2 => ExactSmall08.speed162
  | 3 => ExactSmall08.speed163
  | 4 => ExactSmall08.speed165
  | 5 => speed165
  | 6 => ExactCentral.speed86
  | 7 => ExactBroad.speed99
  | 8 => ExactSmall05.speed167
  | 9 => ExactSmall07.speed80
  | 10 => ExactSmall08.speed171
  | 11 => ExactUpper.speed96
  | 12 => ExactSmall07.speed82
  | 13 => ExactSmall07.speed83
  | 14 => ExactUpper.speed97
  | 15 => ExactUpper.speed98
  | _ => speed160

def leftEnds10 : Nat → Nat
  | 0 => 1742073720
  | 1 => 1747349107
  | 2 => 1747349107
  | 3 => 1747349107
  | 4 => 1753050317
  | 5 => 1754203210
  | 6 => 1754203210
  | 7 => 1754203210
  | 8 => 1767265940
  | 9 => 1767265940
  | 10 => 1769886097
  | 11 => 1770092908
  | 12 => 1773467060
  | 13 => 1773467060
  | 14 => 1773479321
  | 15 => 1775721097
  | _ => 1742073720

def rightEnds10 : Nat → Nat
  | 0 => 1836305626
  | 1 => 1754203211
  | 2 => 1985252857
  | 3 => 2000000001
  | 4 => 1994789567
  | 5 => 1788079670
  | 6 => 1985252857
  | 7 => 2000000001
  | 8 => 1985252857
  | 9 => 2000000001
  | 10 => 2000000001
  | 11 => 1985252857
  | 12 => 1994789567
  | 13 => 2000000001
  | 14 => 1985252857
  | 15 => 1994789567
  | _ => 1836305626
def page10 : Lite.Bank := ⟨words10,leftEnds10,rightEnds10⟩

def words11 : Nat → (Nat → Nat)
  | 0 => ExactUpper.speed99
  | 1 => ExactBroad.speed103
  | 2 => ExactSmall08.speed179
  | 3 => ExactUpper.speed102
  | 4 => ExactNorth.speed56
  | 5 => ExactNorth.speed58
  | 6 => ExactSmall07.speed89
  | 7 => ExactPrime.speed45
  | 8 => ExactPrime.speed46
  | 9 => speed185
  | 10 => ExactNorth.speed62
  | 11 => ExactPrime.speed48
  | 12 => speed188
  | 13 => ExactPrime.speed49
  | 14 => ExactPrime.speed50
  | 15 => ExactUpper.speed114
  | _ => ExactUpper.speed99

def leftEnds11 : Nat → Nat
  | 0 => 1779658792
  | 1 => 1792343939
  | 2 => 1794435844
  | 3 => 1798674207
  | 4 => 1802549698
  | 5 => 1810299813
  | 6 => 1818790807
  | 7 => 1823521018
  | 8 => 1825713258
  | 9 => 1829417115
  | 10 => 1829889832
  | 11 => 1833353598
  | 12 => 1840317087
  | 13 => 1849656428
  | 14 => 1849656428
  | 15 => 1853779058
  | _ => 1779658792

def rightEnds11 : Nat → Nat
  | 0 => 1994789567
  | 1 => 2000000001
  | 2 => 2000000001
  | 3 => 1985252857
  | 4 => 1994789567
  | 5 => 1994789567
  | 6 => 2000000001
  | 7 => 1985252857
  | 8 => 1985252857
  | 9 => 1836305626
  | 10 => 2000000001
  | 11 => 1994789567
  | 12 => 1858063509
  | 13 => 1985252857
  | 14 => 2000000001
  | 15 => 2000000001
  | _ => 1994789567
def page11 : Lite.Bank := ⟨words11,leftEnds11,rightEnds11⟩

def words12 : Nat → (Nat → Nat)
  | 0 => ExactUpper.speed115
  | 1 => ExactPrime.speed52
  | 2 => ExactPrime.speed53
  | 3 => ExactUpper.speed120
  | 4 => ExactPrime.speed54
  | _ => ExactUpper.speed115

def leftEnds12 : Nat → Nat
  | 0 => 1856474292
  | 1 => 1859888549
  | 2 => 1877364322
  | 3 => 1888915032
  | 4 => 1907878402
  | _ => 1856474292

def rightEnds12 : Nat → Nat
  | 0 => 2000000001
  | 1 => 1994789567
  | 2 => 2000000001
  | 3 => 2000000001
  | 4 => 2000000001
  | _ => 2000000001
def page12 : Lite.Bank := ⟨words12,leftEnds12,rightEnds12⟩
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
  | _ => page0

def bank : Lite.Bank where
  words i := (bankPage (Nat.shiftRight i 4)).words (Nat.land i 15)
  lo i := (bankPage (Nat.shiftRight i 4)).lo (Nat.land i 15)
  hi i := (bankPage (Nat.shiftRight i 4)).hi (Nat.land i 15)

end
end Thomson18.Ordered.ExactSmall13
