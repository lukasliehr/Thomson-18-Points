import T18.OrderedBatch
import T18.OrderedSmall09Table04
import T18.OrderedBroadTable04
import T18.OrderedCentralTable01
import T18.OrderedEastTable00
import T18.OrderedNorthTable01
import T18.OrderedPrimeTable04
import T18.OrderedSmall03Table01
import T18.OrderedSmall04Table01
import T18.OrderedSmall05Table02
import T18.OrderedSmall06Table02
import T18.OrderedSmall07Table04
import T18.OrderedSmall08Table04
import T18.OrderedUpperTable05
import T18.OrderedWestTable01

namespace Thomson18.Ordered.ExactSmall09
noncomputable section
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 30000

/- Route the table byte by its upper and lower nibbles. -/

def words0 : Nat → (Nat → Nat)
  | 0 => ExactSmall03.speed0
  | 1 => ExactPrime.speed2
  | 2 => ExactWest.speed3
  | 3 => ExactPrime.speed3
  | 4 => ExactNorth.speed5
  | 5 => ExactBroad.speed9
  | 6 => speed6
  | 7 => ExactSmall05.speed17
  | 8 => ExactCentral.speed8
  | 9 => ExactSmall05.speed20
  | 10 => ExactCentral.speed9
  | 11 => ExactPrime.speed7
  | 12 => ExactPrime.speed8
  | 13 => ExactWest.speed10
  | 14 => ExactPrime.speed10
  | 15 => ExactPrime.speed11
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
  | 1 => 981786702
  | 2 => 989800821
  | 3 => 993505037
  | 4 => 1016713168
  | 5 => 1022597509
  | 6 => 1025527018
  | 7 => 1032426815
  | 8 => 1035328513
  | 9 => 1035882358
  | 10 => 1038774402
  | 11 => 1044098881
  | 12 => 1048808849
  | 13 => 1050668896
  | 14 => 1069535006
  | 15 => 1073802710
  | _ => 755077793
def page0 : Lite.Bank := ⟨words0,leftEnds0,rightEnds0⟩

def words1 : Nat → (Nat → Nat)
  | 0 => ExactPrime.speed13
  | 1 => ExactCentral.speed22
  | 2 => ExactPrime.speed15
  | 3 => ExactPrime.speed16
  | 4 => speed20
  | 5 => speed21
  | 6 => speed22
  | 7 => speed23
  | 8 => ExactSmall05.speed57
  | 9 => ExactPrime.speed18
  | 10 => ExactSmall07.speed20
  | 11 => speed27
  | 12 => ExactSmall07.speed22
  | 13 => speed29
  | 14 => speed30
  | 15 => speed31
  | _ => ExactPrime.speed13

def leftEnds1 : Nat → Nat
  | 0 => 715541752
  | 1 => 728108832
  | 2 => 755077792
  | 3 => 948683298
  | 4 => 1016713167
  | 5 => 1038774401
  | 6 => 1043889679
  | 7 => 1069535005
  | 8 => 1122497216
  | 9 => 1122497216
  | 10 => 1122497216
  | 11 => 1140175425
  | 12 => 1140175425
  | 13 => 1140175425
  | 14 => 1140175425
  | 15 => 1140175425
  | _ => 715541752

def rightEnds1 : Nat → Nat
  | 0 => 1122497217
  | 1 => 1109117881
  | 2 => 1122497217
  | 3 => 1122497217
  | 4 => 1025527018
  | 5 => 1122497217
  | 6 => 1122497217
  | 7 => 1122497217
  | 8 => 1432603436
  | 9 => 1480938606
  | 10 => 1836305626
  | 11 => 1209159169
  | 12 => 1222564495
  | 13 => 1233215654
  | 14 => 1241799459
  | 15 => 1254058988
  | _ => 1122497217
def page1 : Lite.Bank := ⟨words1,leftEnds1,rightEnds1⟩

def words2 : Nat → (Nat → Nat)
  | 0 => speed32
  | 1 => speed33
  | 2 => ExactEast.speed23
  | 3 => ExactPrime.speed19
  | 4 => ExactWest.speed27
  | 5 => ExactPrime.speed20
  | 6 => ExactPrime.speed21
  | 7 => ExactSmall07.speed29
  | 8 => speed40
  | 9 => ExactUpper.speed42
  | 10 => ExactSmall07.speed31
  | 11 => speed43
  | 12 => ExactSmall07.speed32
  | 13 => speed45
  | 14 => speed46
  | 15 => speed47
  | _ => speed32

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
  | 0 => 1269181173
  | 1 => 1276974528
  | 2 => 1371130921
  | 3 => 1480938606
  | 4 => 1494382533
  | 5 => 1514324653
  | 6 => 1586583877
  | 7 => 1603855543
  | 8 => 1611320143
  | 9 => 1655918445
  | 10 => 1658064882
  | 11 => 1663484041
  | 12 => 1695483396
  | 13 => 1696245383
  | 14 => 1718739624
  | 15 => 1731665079
  | _ => 1269181173
def page2 : Lite.Bank := ⟨words2,leftEnds2,rightEnds2⟩

def words3 : Nat → (Nat → Nat)
  | 0 => ExactSmall07.speed33
  | 1 => speed49
  | 2 => ExactSmall07.speed35
  | 3 => ExactPrime.speed22
  | 4 => ExactCentral.speed40
  | 5 => ExactBroad.speed41
  | 6 => ExactSmall07.speed38
  | 7 => speed55
  | 8 => speed56
  | 9 => ExactPrime.speed23
  | 10 => ExactSmall08.speed73
  | 11 => ExactSmall07.speed39
  | 12 => ExactSmall07.speed40
  | 13 => ExactSmall07.speed41
  | 14 => ExactWest.speed32
  | 15 => ExactPrime.speed24
  | _ => ExactSmall07.speed33

def leftEnds3 : Nat → Nat
  | 0 => 1140175425
  | 1 => 1140175425
  | 2 => 1140175425
  | 3 => 1147714423
  | 4 => 1147714423
  | 5 => 1147714423
  | 6 => 1147714423
  | 7 => 1147714423
  | 8 => 1147714423
  | 9 => 1209159168
  | 10 => 1224744871
  | 11 => 1224744871
  | 12 => 1224744871
  | 13 => 1224744871
  | 14 => 1225587978
  | 15 => 1241799458
  | _ => 1140175425

def rightEnds3 : Nat → Nat
  | 0 => 1734018699
  | 1 => 1829417116
  | 2 => 1836305626
  | 3 => 1586583877
  | 4 => 1599139894
  | 5 => 1617791210
  | 6 => 1692113589
  | 7 => 1696245383
  | 8 => 1836305626
  | 9 => 1655918445
  | 10 => 1344180363
  | 11 => 1734018699
  | 12 => 1829417116
  | 13 => 1858063509
  | 14 => 1655918445
  | 15 => 1655918445
  | _ => 1734018699
def page3 : Lite.Bank := ⟨words3,leftEnds3,rightEnds3⟩

def words4 : Nat → (Nat → Nat)
  | 0 => ExactWest.speed34
  | 1 => ExactPrime.speed25
  | 2 => ExactUpper.speed50
  | 3 => ExactSmall08.speed80
  | 4 => speed68
  | 5 => ExactPrime.speed26
  | 6 => ExactBroad.speed53
  | 7 => speed71
  | 8 => speed72
  | 9 => ExactCentral.speed48
  | 10 => ExactPrime.speed27
  | 11 => ExactWest.speed38
  | 12 => ExactBroad.speed56
  | 13 => ExactBroad.speed57
  | 14 => ExactNorth.speed35
  | 15 => speed79
  | _ => ExactWest.speed34

def leftEnds4 : Nat → Nat
  | 0 => 1241799458
  | 1 => 1241799458
  | 2 => 1241799458
  | 3 => 1241799458
  | 4 => 1241799458
  | 5 => 1255669225
  | 6 => 1262800041
  | 7 => 1276974527
  | 8 => 1276974527
  | 9 => 1278539770
  | 10 => 1294088074
  | 11 => 1294088074
  | 12 => 1294088074
  | 13 => 1294088074
  | 14 => 1294088074
  | 15 => 1294088074
  | _ => 1241799458

def rightEnds4 : Nat → Nat
  | 0 => 1667952606
  | 1 => 1685842785
  | 2 => 1715245142
  | 3 => 1718739624
  | 4 => 1836305626
  | 5 => 1666344864
  | 6 => 1695483396
  | 7 => 1294088075
  | 8 => 1695483396
  | 9 => 1695483396
  | 10 => 1695483396
  | 11 => 1707238690
  | 12 => 1728775273
  | 13 => 1731665079
  | 14 => 1753471969
  | 15 => 1836305626
  | _ => 1667952606
def page4 : Lite.Bank := ⟨words4,leftEnds4,rightEnds4⟩

def words5 : Nat → (Nat → Nat)
  | 0 => ExactSmall07.speed48
  | 1 => ExactBroad.speed63
  | 2 => ExactPrime.speed29
  | 3 => ExactWest.speed41
  | 4 => ExactSmall08.speed103
  | 5 => ExactSmall05.speed111
  | 6 => ExactPrime.speed31
  | 7 => ExactWest.speed43
  | 8 => speed88
  | 9 => ExactNorth.speed39
  | 10 => ExactSmall05.speed117
  | 11 => speed91
  | 12 => speed92
  | 13 => speed93
  | 14 => ExactUpper.speed65
  | 15 => ExactPrime.speed33
  | _ => ExactSmall07.speed48

def leftEnds5 : Nat → Nat
  | 0 => 1294088074
  | 1 => 1298776673
  | 2 => 1314085555
  | 3 => 1329218134
  | 4 => 1338942487
  | 5 => 1344160326
  | 6 => 1344180362
  | 7 => 1344180362
  | 8 => 1344180362
  | 9 => 1344180362
  | 10 => 1344180362
  | 11 => 1387359716
  | 12 => 1387359716
  | 13 => 1387359716
  | 14 => 1391677758
  | 15 => 1430652642
  | _ => 1294088074

def rightEnds5 : Nat → Nat
  | 0 => 1858063509
  | 1 => 1734018699
  | 2 => 1734018699
  | 3 => 1734018699
  | 4 => 1829417116
  | 5 => 1829417116
  | 6 => 1734018699
  | 7 => 1745514494
  | 8 => 1759778637
  | 9 => 1790759853
  | 10 => 1858063509
  | 11 => 1430652643
  | 12 => 1465184966
  | 13 => 1829417116
  | 14 => 1829417116
  | 15 => 1829417116
  | _ => 1858063509
def page5 : Lite.Bank := ⟨words5,leftEnds5,rightEnds5⟩

def words6 : Nat → (Nat → Nat)
  | 0 => ExactWest.speed46
  | 1 => speed97
  | 2 => ExactPrime.speed34
  | 3 => ExactCentral.speed65
  | 4 => ExactBroad.speed77
  | 5 => ExactUpper.speed71
  | 6 => speed102
  | 7 => speed103
  | 8 => ExactNorth.speed43
  | 9 => speed105
  | 10 => speed106
  | 11 => speed107
  | 12 => ExactSmall05.speed140
  | 13 => ExactUpper.speed77
  | 14 => speed110
  | 15 => ExactUpper.speed79
  | _ => ExactWest.speed46

def leftEnds6 : Nat → Nat
  | 0 => 1451470628
  | 1 => 1458867484
  | 2 => 1465184965
  | 3 => 1465184965
  | 4 => 1465184965
  | 5 => 1465706087
  | 6 => 1474568615
  | 7 => 1480938605
  | 8 => 1529802057
  | 9 => 1536229149
  | 10 => 1536229149
  | 11 => 1536229149
  | 12 => 1536229149
  | 13 => 1536229149
  | 14 => 1536229149
  | 15 => 1536229149
  | _ => 1451470628

def rightEnds6 : Nat → Nat
  | 0 => 1829417116
  | 1 => 1858063509
  | 2 => 1829417116
  | 3 => 1840317088
  | 4 => 1858063509
  | 5 => 1858063509
  | 6 => 1611320143
  | 7 => 1663484041
  | 8 => 1858063509
  | 9 => 1599466892
  | 10 => 1624330923
  | 11 => 1645081864
  | 12 => 1886999466
  | 13 => 1894404124
  | 14 => 1985252857
  | 15 => 1987534739
  | _ => 1829417116
def page6 : Lite.Bank := ⟨words6,leftEnds6,rightEnds6⟩

def words7 : Nat → (Nat → Nat)
  | 0 => speed112
  | 1 => ExactSmall05.speed144
  | 2 => speed114
  | 3 => speed115
  | 4 => ExactSmall04.speed126
  | 5 => speed117
  | 6 => ExactUpper.speed83
  | 7 => speed119
  | 8 => ExactNorth.speed49
  | 9 => speed121
  | 10 => ExactEast.speed49
  | 11 => speed123
  | 12 => ExactPrime.speed40
  | 13 => ExactSmall08.speed147
  | 14 => speed126
  | 15 => speed127
  | _ => speed112

def leftEnds7 : Nat → Nat
  | 0 => 1536229149
  | 1 => 1536229149
  | 2 => 1561787166
  | 3 => 1586562054
  | 4 => 1594457379
  | 5 => 1599466891
  | 6 => 1599466891
  | 7 => 1617791209
  | 8 => 1624330922
  | 9 => 1651196822
  | 10 => 1651196822
  | 11 => 1655918444
  | 12 => 1658401138
  | 13 => 1676075446
  | 14 => 1676075446
  | 15 => 1679638477
  | _ => 1536229149

def rightEnds7 : Nat → Nat
  | 0 => 1994789567
  | 1 => 2000000001
  | 2 => 1663484041
  | 3 => 1658064882
  | 4 => 1858063509
  | 5 => 1627972462
  | 6 => 1987534739
  | 7 => 1696245383
  | 8 => 2000000001
  | 9 => 1684770295
  | 10 => 2000000001
  | 11 => 1718739624
  | 12 => 1987534739
  | 13 => 1985252857
  | 14 => 2000000001
  | 15 => 1753050318
  | _ => 1994789567
def page7 : Lite.Bank := ⟨words7,leftEnds7,rightEnds7⟩

def words8 : Nat → (Nat → Nat)
  | 0 => speed128
  | 1 => speed129
  | 2 => ExactSmall07.speed72
  | 3 => ExactSmall07.speed73
  | 4 => ExactSmall07.speed75
  | 5 => ExactPrime.speed42
  | 6 => ExactSmall08.speed149
  | 7 => speed135
  | 8 => speed136
  | 9 => speed137
  | 10 => speed138
  | 11 => speed139
  | 12 => ExactCentral.speed86
  | 13 => ExactBroad.speed99
  | 14 => speed142
  | 15 => speed143
  | _ => speed128

def leftEnds8 : Nat → Nat
  | 0 => 1679638477
  | 1 => 1679638477
  | 2 => 1680246679
  | 3 => 1680246679
  | 4 => 1683800883
  | 5 => 1684770294
  | 6 => 1685842784
  | 7 => 1691300327
  | 8 => 1695483395
  | 9 => 1708215443
  | 10 => 1731665078
  | 11 => 1734018698
  | 12 => 1754203210
  | 13 => 1754203210
  | 14 => 1759778636
  | 15 => 1767106093
  | _ => 1679638477

def rightEnds8 : Nat → Nat
  | 0 => 1859888550
  | 1 => 1994789567
  | 2 => 1730672963
  | 3 => 1985252857
  | 4 => 1994789567
  | 5 => 2000000001
  | 6 => 1718739624
  | 7 => 2000000001
  | 8 => 1731665079
  | 9 => 2000000001
  | 10 => 1836305626
  | 11 => 1759778637
  | 12 => 1985252857
  | 13 => 2000000001
  | 14 => 1858063509
  | 15 => 1858063509
  | _ => 1859888550
def page8 : Lite.Bank := ⟨words8,leftEnds8,rightEnds8⟩

def words9 : Nat → (Nat → Nat)
  | 0 => ExactSmall05.speed167
  | 1 => ExactSmall07.speed81
  | 2 => ExactSmall07.speed82
  | 3 => speed147
  | 4 => ExactSmall04.speed145
  | 5 => ExactSmall04.speed146
  | 6 => speed150
  | 7 => ExactSmall07.speed84
  | 8 => ExactBroad.speed103
  | 9 => ExactSmall06.speed179
  | 10 => ExactNorth.speed56
  | 11 => ExactSmall07.speed89
  | 12 => ExactSmall04.speed164
  | 13 => ExactSmall07.speed90
  | 14 => ExactNorth.speed62
  | 15 => ExactPrime.speed50
  | _ => ExactSmall05.speed167

def leftEnds9 : Nat → Nat
  | 0 => 1767265940
  | 1 => 1773467060
  | 2 => 1773467060
  | 3 => 1788079669
  | 4 => 1788079669
  | 5 => 1788079669
  | 6 => 1790759852
  | 7 => 1792343939
  | 8 => 1792343939
  | 9 => 1800783398
  | 10 => 1802549698
  | 11 => 1818790807
  | 12 => 1828437971
  | 13 => 1829417115
  | 14 => 1829889832
  | 15 => 1849656428
  | _ => 1767265940

def rightEnds9 : Nat → Nat
  | 0 => 1985252857
  | 1 => 1805321417
  | 2 => 1994789567
  | 3 => 1822423909
  | 4 => 1985252857
  | 5 => 1995301708
  | 6 => 1858063509
  | 7 => 1826608004
  | 8 => 2000000001
  | 9 => 1858063509
  | 10 => 1994789567
  | 11 => 2000000001
  | 12 => 1994789567
  | 13 => 1858063509
  | 14 => 2000000001
  | 15 => 2000000001
  | _ => 1985252857
def page9 : Lite.Bank := ⟨words9,leftEnds9,rightEnds9⟩

def words10 : Nat → (Nat → Nat)
  | 0 => ExactUpper.speed115
  | 1 => ExactPrime.speed52
  | 2 => ExactPrime.speed54
  | 3 => speed163
  | _ => ExactUpper.speed115

def leftEnds10 : Nat → Nat
  | 0 => 1856474292
  | 1 => 1859888549
  | 2 => 1907878402
  | 3 => 1910174595
  | _ => 1856474292

def rightEnds10 : Nat → Nat
  | 0 => 2000000001
  | 1 => 1994789567
  | 2 => 2000000001
  | 3 => 2000000001
  | _ => 2000000001
def page10 : Lite.Bank := ⟨words10,leftEnds10,rightEnds10⟩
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
  | _ => page0

def bank : Lite.Bank where
  words i := (bankPage (Nat.shiftRight i 4)).words (Nat.land i 15)
  lo i := (bankPage (Nat.shiftRight i 4)).lo (Nat.land i 15)
  hi i := (bankPage (Nat.shiftRight i 4)).hi (Nat.land i 15)

end
end Thomson18.Ordered.ExactSmall09
