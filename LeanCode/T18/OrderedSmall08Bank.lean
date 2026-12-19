import T18.OrderedBatch
import T18.OrderedSmall08Table04
import T18.OrderedBroadTable04
import T18.OrderedCentralTable01
import T18.OrderedEastTable00
import T18.OrderedNorthTable01
import T18.OrderedPrimeTable04
import T18.OrderedSmall02Table01
import T18.OrderedSmall04Table01
import T18.OrderedSmall05Table02
import T18.OrderedSmall06Table02
import T18.OrderedSmall07Table04
import T18.OrderedUpperTable05

namespace Thomson18.Ordered.ExactSmall08
noncomputable section
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 30000

/- Route the table byte by its upper and lower nibbles. -/

def words0 : Nat → (Nat → Nat)
  | 0 => speed0
  | 1 => speed1
  | 2 => ExactPrime.speed0
  | 3 => ExactBroad.speed0
  | 4 => ExactPrime.speed1
  | 5 => ExactPrime.speed2
  | 6 => ExactUpper.speed3
  | 7 => ExactPrime.speed3
  | 8 => ExactBroad.speed4
  | 9 => ExactBroad.speed5
  | 10 => ExactUpper.speed6
  | 11 => ExactUpper.speed7
  | 12 => ExactUpper.speed8
  | 13 => ExactNorth.speed5
  | 14 => ExactBroad.speed9
  | 15 => ExactPrime.speed5
  | _ => speed0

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
  | 0 => 827755491
  | 1 => 853919875
  | 2 => 953784915
  | 3 => 968352036
  | 4 => 978624374
  | 5 => 981786702
  | 6 => 982703244
  | 7 => 993505037
  | 8 => 996947907
  | 9 => 1001524967
  | 10 => 1004841114
  | 11 => 1009903525
  | 12 => 1014744138
  | 13 => 1016713168
  | 14 => 1022597509
  | 15 => 1024648783
  | _ => 827755491
def page0 : Lite.Bank := ⟨words0,leftEnds0,rightEnds0⟩

def words1 : Nat → (Nat → Nat)
  | 0 => ExactPrime.speed6
  | 1 => ExactSmall05.speed17
  | 2 => ExactUpper.speed12
  | 3 => ExactCentral.speed8
  | 4 => ExactSmall05.speed20
  | 5 => ExactCentral.speed9
  | 6 => speed22
  | 7 => ExactPrime.speed7
  | 8 => ExactPrime.speed8
  | 9 => ExactUpper.speed16
  | 10 => ExactUpper.speed17
  | 11 => ExactPrime.speed9
  | 12 => ExactPrime.speed10
  | 13 => ExactUpper.speed20
  | 14 => ExactPrime.speed11
  | 15 => ExactBroad.speed20
  | _ => ExactPrime.speed6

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
  | 10 => 715541752
  | 11 => 715541752
  | 12 => 715541752
  | 13 => 715541752
  | 14 => 715541752
  | 15 => 715541752
  | _ => 715541752

def rightEnds1 : Nat → Nat
  | 0 => 1029516940
  | 1 => 1032426815
  | 2 => 1032982216
  | 3 => 1035328513
  | 4 => 1035882358
  | 5 => 1038774402
  | 6 => 1043889680
  | 7 => 1044098881
  | 8 => 1048808849
  | 9 => 1062876129
  | 10 => 1066632863
  | 11 => 1066726361
  | 12 => 1069535006
  | 13 => 1071403346
  | 14 => 1073802710
  | 15 => 1083578550
  | _ => 1029516940
def page1 : Lite.Bank := ⟨words1,leftEnds1,rightEnds1⟩

def words2 : Nat → (Nat → Nat)
  | 0 => ExactSmall02.speed33
  | 1 => ExactUpper.speed23
  | 2 => ExactPrime.speed13
  | 3 => ExactPrime.speed15
  | 4 => ExactNorth.speed17
  | 5 => ExactSmall04.speed39
  | 6 => ExactPrime.speed16
  | 7 => speed39
  | 8 => speed40
  | 9 => speed41
  | 10 => ExactSmall06.speed53
  | 11 => ExactUpper.speed33
  | 12 => ExactSmall05.speed57
  | 13 => ExactPrime.speed18
  | 14 => ExactSmall07.speed20
  | 15 => ExactSmall07.speed21
  | _ => ExactSmall02.speed33

def leftEnds2 : Nat → Nat
  | 0 => 715541752
  | 1 => 715541752
  | 2 => 715541752
  | 3 => 755077792
  | 4 => 827755490
  | 5 => 853919874
  | 6 => 948683298
  | 7 => 1016713167
  | 8 => 1035882357
  | 9 => 1062876128
  | 10 => 1071403345
  | 11 => 1122497216
  | 12 => 1122497216
  | 13 => 1122497216
  | 14 => 1122497216
  | 15 => 1140175425
  | _ => 715541752

def rightEnds2 : Nat → Nat
  | 0 => 1088074046
  | 1 => 1098659301
  | 2 => 1122497217
  | 3 => 1122497217
  | 4 => 1122497217
  | 5 => 1122497217
  | 6 => 1122497217
  | 7 => 1043889680
  | 8 => 1122497217
  | 9 => 1066632863
  | 10 => 1122497217
  | 11 => 1363947434
  | 12 => 1432603436
  | 13 => 1480938606
  | 14 => 1836305626
  | 15 => 1147714424
  | _ => 1088074046
def page2 : Lite.Bank := ⟨words2,leftEnds2,rightEnds2⟩

def words3 : Nat → (Nat → Nat)
  | 0 => ExactSmall07.speed22
  | 1 => ExactSmall07.speed23
  | 2 => ExactEast.speed23
  | 3 => ExactNorth.speed24
  | 4 => ExactBroad.speed32
  | 5 => ExactPrime.speed19
  | 6 => ExactUpper.speed37
  | 7 => ExactPrime.speed20
  | 8 => ExactUpper.speed39
  | 9 => ExactUpper.speed40
  | 10 => speed58
  | 11 => ExactBroad.speed37
  | 12 => ExactPrime.speed21
  | 13 => ExactUpper.speed42
  | 14 => ExactSmall07.speed32
  | 15 => ExactSmall07.speed34
  | _ => ExactSmall07.speed22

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
  | 0 => 1222564495
  | 1 => 1255669226
  | 2 => 1371130921
  | 3 => 1444421200
  | 4 => 1474568616
  | 5 => 1480938606
  | 6 => 1508758630
  | 7 => 1514324653
  | 8 => 1520913920
  | 9 => 1527474764
  | 10 => 1561787167
  | 11 => 1586562055
  | 12 => 1586583877
  | 13 => 1655918445
  | 14 => 1695483396
  | 15 => 1827487514
  | _ => 1222564495
def page3 : Lite.Bank := ⟨words3,leftEnds3,rightEnds3⟩

def words4 : Nat → (Nat → Nat)
  | 0 => ExactSmall07.speed35
  | 1 => ExactPrime.speed22
  | 2 => ExactBroad.speed41
  | 3 => ExactUpper.speed44
  | 4 => ExactSmall02.speed63
  | 5 => ExactPrime.speed23
  | 6 => ExactUpper.speed46
  | 7 => speed71
  | 8 => ExactUpper.speed47
  | 9 => speed73
  | 10 => speed74
  | 11 => ExactSmall07.speed41
  | 12 => ExactBroad.speed48
  | 13 => ExactPrime.speed24
  | 14 => ExactPrime.speed25
  | 15 => ExactUpper.speed50
  | _ => ExactSmall07.speed35

def leftEnds4 : Nat → Nat
  | 0 => 1140175425
  | 1 => 1147714423
  | 2 => 1147714423
  | 3 => 1147714423
  | 4 => 1158475676
  | 5 => 1209159168
  | 6 => 1211637690
  | 7 => 1222564494
  | 8 => 1222564494
  | 9 => 1224744871
  | 10 => 1224744871
  | 11 => 1224744871
  | 12 => 1233215653
  | 13 => 1241799458
  | 14 => 1241799458
  | 15 => 1241799458
  | _ => 1140175425

def rightEnds4 : Nat → Nat
  | 0 => 1836305626
  | 1 => 1586583877
  | 2 => 1617791210
  | 3 => 1635007156
  | 4 => 1655918445
  | 5 => 1655918445
  | 6 => 1655918445
  | 7 => 1262800042
  | 8 => 1695483396
  | 9 => 1344180363
  | 10 => 1465706088
  | 11 => 1858063509
  | 12 => 1734018699
  | 13 => 1655918445
  | 14 => 1685842785
  | 15 => 1715245142
  | _ => 1836305626
def page4 : Lite.Bank := ⟨words4,leftEnds4,rightEnds4⟩

def words5 : Nat → (Nat → Nat)
  | 0 => speed80
  | 1 => speed81
  | 2 => speed82
  | 3 => ExactPrime.speed26
  | 4 => ExactBroad.speed53
  | 5 => speed85
  | 6 => speed86
  | 7 => ExactBroad.speed54
  | 8 => ExactPrime.speed27
  | 9 => ExactBroad.speed56
  | 10 => ExactBroad.speed57
  | 11 => ExactUpper.speed55
  | 12 => ExactUpper.speed56
  | 13 => ExactNorth.speed35
  | 14 => speed94
  | 15 => ExactUpper.speed58
  | _ => speed80

def leftEnds5 : Nat → Nat
  | 0 => 1241799458
  | 1 => 1254058987
  | 2 => 1254058987
  | 3 => 1255669225
  | 4 => 1262800041
  | 5 => 1269181172
  | 6 => 1269181172
  | 7 => 1284781671
  | 8 => 1294088074
  | 9 => 1294088074
  | 10 => 1294088074
  | 11 => 1294088074
  | 12 => 1294088074
  | 13 => 1294088074
  | 14 => 1294088074
  | 15 => 1294088074
  | _ => 1241799458

def rightEnds5 : Nat → Nat
  | 0 => 1718739624
  | 1 => 1262800042
  | 2 => 1695483396
  | 3 => 1666344864
  | 4 => 1695483396
  | 5 => 1314085556
  | 6 => 1734018699
  | 7 => 1695483396
  | 8 => 1695483396
  | 9 => 1728775273
  | 10 => 1731665079
  | 11 => 1734550070
  | 12 => 1740305705
  | 13 => 1753471969
  | 14 => 1767106094
  | 15 => 1793506048
  | _ => 1718739624
def page5 : Lite.Bank := ⟨words5,leftEnds5,rightEnds5⟩

def words6 : Nat → (Nat → Nat)
  | 0 => ExactBroad.speed61
  | 1 => ExactBroad.speed63
  | 2 => ExactUpper.speed59
  | 3 => ExactPrime.speed29
  | 4 => speed100
  | 5 => ExactSmall05.speed109
  | 6 => speed102
  | 7 => speed103
  | 8 => ExactSmall05.speed111
  | 9 => ExactPrime.speed31
  | 10 => ExactNorth.speed39
  | 11 => ExactUpper.speed64
  | 12 => ExactSmall05.speed117
  | 13 => speed109
  | 14 => speed110
  | 15 => speed111
  | _ => ExactBroad.speed61

def leftEnds6 : Nat → Nat
  | 0 => 1296464750
  | 1 => 1298776673
  | 2 => 1309511683
  | 3 => 1314085555
  | 4 => 1322409537
  | 5 => 1322409537
  | 6 => 1338942487
  | 7 => 1338942487
  | 8 => 1344160326
  | 9 => 1344180362
  | 10 => 1344180362
  | 11 => 1344180362
  | 12 => 1344180362
  | 13 => 1359541320
  | 14 => 1359693709
  | 15 => 1359693709
  | _ => 1296464750

def rightEnds6 : Nat → Nat
  | 0 => 1734018699
  | 1 => 1734018699
  | 2 => 1734018699
  | 3 => 1734018699
  | 4 => 1395982445
  | 5 => 1829417116
  | 6 => 1408107590
  | 7 => 1829417116
  | 8 => 1829417116
  | 9 => 1734018699
  | 10 => 1790759853
  | 11 => 1800783399
  | 12 => 1858063509
  | 13 => 1363947434
  | 14 => 1424347916
  | 15 => 1829417116
  | _ => 1734018699
def page6 : Lite.Bank := ⟨words6,leftEnds6,rightEnds6⟩

def words7 : Nat → (Nat → Nat)
  | 0 => ExactUpper.speed65
  | 1 => ExactSmall02.speed98
  | 2 => ExactUpper.speed66
  | 3 => speed115
  | 4 => ExactBroad.speed70
  | 5 => ExactUpper.speed68
  | 6 => ExactBroad.speed72
  | 7 => ExactPrime.speed33
  | 8 => ExactBroad.speed75
  | 9 => ExactPrime.speed34
  | 10 => ExactBroad.speed77
  | 11 => ExactUpper.speed71
  | 12 => speed124
  | 13 => speed125
  | 14 => ExactNorth.speed43
  | 15 => speed127
  | _ => ExactUpper.speed65

def leftEnds7 : Nat → Nat
  | 0 => 1391677758
  | 1 => 1395265918
  | 2 => 1395982444
  | 3 => 1408107589
  | 4 => 1408107589
  | 5 => 1412362200
  | 6 => 1424347915
  | 7 => 1430652642
  | 8 => 1448712181
  | 9 => 1465184965
  | 10 => 1465184965
  | 11 => 1465706087
  | 12 => 1514324652
  | 13 => 1529802057
  | 14 => 1529802057
  | 15 => 1536229149
  | _ => 1391677758

def rightEnds7 : Nat → Nat
  | 0 => 1829417116
  | 1 => 1829417116
  | 2 => 1829417116
  | 3 => 1430652643
  | 4 => 1829417116
  | 5 => 1829417116
  | 6 => 1829417116
  | 7 => 1829417116
  | 8 => 1829417116
  | 9 => 1829417116
  | 10 => 1858063509
  | 11 => 1858063509
  | 12 => 1561787167
  | 13 => 1594457380
  | 14 => 1858063509
  | 15 => 1584390841
  | _ => 1829417116
def page7 : Lite.Bank := ⟨words7,leftEnds7,rightEnds7⟩

def words8 : Nat → (Nat → Nat)
  | 0 => ExactSmall07.speed61
  | 1 => ExactSmall07.speed64
  | 2 => speed130
  | 3 => ExactPrime.speed35
  | 4 => ExactBroad.speed81
  | 5 => ExactUpper.speed76
  | 6 => ExactSmall05.speed140
  | 7 => ExactUpper.speed77
  | 8 => speed136
  | 9 => ExactUpper.speed78
  | 10 => ExactUpper.speed79
  | 11 => ExactSmall05.speed144
  | 12 => ExactNorth.speed48
  | 13 => speed141
  | 14 => ExactUpper.speed83
  | 15 => ExactUpper.speed84
  | _ => ExactSmall07.speed61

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
  | 11 => 1536229149
  | 12 => 1584390840
  | 13 => 1599139893
  | 14 => 1599466891
  | 15 => 1605132687
  | _ => 1536229149

def rightEnds8 : Nat → Nat
  | 0 => 1654826561
  | 1 => 1683800884
  | 2 => 1684770295
  | 3 => 1829417116
  | 4 => 1843574513
  | 5 => 1883817132
  | 6 => 1886999466
  | 7 => 1894404124
  | 8 => 1910174596
  | 9 => 1936173284
  | 10 => 1987534739
  | 11 => 2000000001
  | 12 => 1987534739
  | 13 => 1617791210
  | 14 => 1987534739
  | 15 => 2000000001
  | _ => 1654826561
def page8 : Lite.Bank := ⟨words8,leftEnds8,rightEnds8⟩

def words9 : Nat → (Nat → Nat)
  | 0 => ExactNorth.speed49
  | 1 => ExactPrime.speed40
  | 2 => speed146
  | 3 => speed147
  | 4 => ExactPrime.speed42
  | 5 => speed149
  | 6 => speed150
  | 7 => speed151
  | 8 => ExactSmall07.speed77
  | 9 => speed153
  | 10 => ExactBroad.speed93
  | 11 => speed155
  | 12 => speed156
  | 13 => ExactUpper.speed92
  | 14 => speed158
  | 15 => ExactBroad.speed97
  | _ => ExactNorth.speed49

def leftEnds9 : Nat → Nat
  | 0 => 1624330922
  | 1 => 1658401138
  | 2 => 1666344863
  | 3 => 1676075446
  | 4 => 1684770294
  | 5 => 1685842784
  | 6 => 1695483395
  | 7 => 1707238689
  | 8 => 1715245141
  | 9 => 1727202623
  | 10 => 1727202623
  | 11 => 1728775272
  | 12 => 1730672962
  | 13 => 1730672962
  | 14 => 1734018698
  | 15 => 1735276754
  | _ => 1624330922

def rightEnds9 : Nat → Nat
  | 0 => 2000000001
  | 1 => 1987534739
  | 2 => 1836305626
  | 3 => 1985252857
  | 4 => 2000000001
  | 5 => 1718739624
  | 6 => 1836305626
  | 7 => 1731665079
  | 8 => 1836305626
  | 9 => 1754203211
  | 10 => 1985252857
  | 11 => 1836305626
  | 12 => 1743911955
  | 13 => 1985252857
  | 14 => 1858063509
  | 15 => 1994789567
  | _ => 2000000001
def page9 : Lite.Bank := ⟨words9,leftEnds9,rightEnds9⟩

def words10 : Nat → (Nat → Nat)
  | 0 => speed160
  | 1 => ExactUpper.speed93
  | 2 => speed162
  | 3 => speed163
  | 4 => speed164
  | 5 => speed165
  | 6 => speed166
  | 7 => ExactCentral.speed86
  | 8 => ExactBroad.speed99
  | 9 => speed169
  | 10 => ExactSmall05.speed167
  | 11 => speed171
  | 12 => ExactUpper.speed96
  | 13 => ExactUpper.speed97
  | 14 => speed174
  | 15 => ExactUpper.speed98
  | _ => speed160

def leftEnds10 : Nat → Nat
  | 0 => 1740305704
  | 1 => 1743911954
  | 2 => 1747349107
  | 3 => 1747349107
  | 4 => 1753050317
  | 5 => 1753050317
  | 6 => 1753471968
  | 7 => 1754203210
  | 8 => 1754203210
  | 9 => 1756935072
  | 10 => 1767265940
  | 11 => 1769886097
  | 12 => 1770092908
  | 13 => 1773479321
  | 14 => 1775721097
  | 15 => 1775721097
  | _ => 1740305704

def rightEnds10 : Nat → Nat
  | 0 => 1793506048
  | 1 => 1985252857
  | 2 => 1985252857
  | 3 => 2000000001
  | 4 => 1789744512
  | 5 => 1994789567
  | 6 => 1767106094
  | 7 => 1985252857
  | 8 => 2000000001
  | 9 => 1858063509
  | 10 => 1985252857
  | 11 => 2000000001
  | 12 => 1985252857
  | 13 => 1985252857
  | 14 => 1810299814
  | 15 => 1994789567
  | _ => 1793506048
def page10 : Lite.Bank := ⟨words10,leftEnds10,rightEnds10⟩

def words11 : Nat → (Nat → Nat)
  | 0 => ExactUpper.speed99
  | 1 => ExactBroad.speed102
  | 2 => ExactBroad.speed103
  | 3 => speed179
  | 4 => speed180
  | 5 => ExactUpper.speed102
  | 6 => ExactNorth.speed56
  | 7 => speed183
  | 8 => ExactBroad.speed105
  | 9 => speed185
  | 10 => ExactBroad.speed106
  | 11 => ExactNorth.speed58
  | 12 => ExactPrime.speed45
  | 13 => ExactPrime.speed46
  | 14 => ExactBroad.speed109
  | 15 => ExactSmall07.speed90
  | _ => ExactUpper.speed99

def leftEnds11 : Nat → Nat
  | 0 => 1779658792
  | 1 => 1789744511
  | 2 => 1792343939
  | 3 => 1794435844
  | 4 => 1798674207
  | 5 => 1798674207
  | 6 => 1802549698
  | 7 => 1805321416
  | 8 => 1805321416
  | 9 => 1809004366
  | 10 => 1809004366
  | 11 => 1810299813
  | 12 => 1823521018
  | 13 => 1825713258
  | 14 => 1826608003
  | 15 => 1829417115
  | _ => 1779658792

def rightEnds11 : Nat → Nat
  | 0 => 1994789567
  | 1 => 1994789567
  | 2 => 2000000001
  | 3 => 2000000001
  | 4 => 1800341330
  | 5 => 1985252857
  | 6 => 1994789567
  | 7 => 1830624325
  | 8 => 1994789567
  | 9 => 1829889833
  | 10 => 2000000001
  | 11 => 1994789567
  | 12 => 1985252857
  | 13 => 1985252857
  | 14 => 2000000001
  | 15 => 1858063509
  | _ => 1994789567
def page11 : Lite.Bank := ⟨words11,leftEnds11,rightEnds11⟩

def words12 : Nat → (Nat → Nat)
  | 0 => speed192
  | 1 => ExactNorth.speed62
  | 2 => ExactBroad.speed110
  | 3 => ExactPrime.speed48
  | 4 => ExactBroad.speed111
  | 5 => speed197
  | 6 => ExactPrime.speed49
  | 7 => ExactPrime.speed50
  | 8 => ExactUpper.speed114
  | 9 => ExactBroad.speed116
  | 10 => ExactUpper.speed115
  | 11 => ExactPrime.speed52
  | 12 => ExactPrime.speed53
  | 13 => ExactUpper.speed120
  | 14 => speed206
  | 15 => ExactPrime.speed54
  | _ => speed192

def leftEnds12 : Nat → Nat
  | 0 => 1829889832
  | 1 => 1829889832
  | 2 => 1830624324
  | 3 => 1833353598
  | 4 => 1837389452
  | 5 => 1843574512
  | 6 => 1849656428
  | 7 => 1849656428
  | 8 => 1853779058
  | 9 => 1856340486
  | 10 => 1856474292
  | 11 => 1859888549
  | 12 => 1877364322
  | 13 => 1888915032
  | 14 => 1894404123
  | 15 => 1907878402
  | _ => 1829889832

def rightEnds12 : Nat → Nat
  | 0 => 1856474293
  | 1 => 2000000001
  | 2 => 1994789567
  | 3 => 1994789567
  | 4 => 2000000001
  | 5 => 1886999466
  | 6 => 1985252857
  | 7 => 2000000001
  | 8 => 2000000001
  | 9 => 2000000001
  | 10 => 2000000001
  | 11 => 1994789567
  | 12 => 2000000001
  | 13 => 2000000001
  | 14 => 1910174596
  | 15 => 2000000001
  | _ => 1856474293
def page12 : Lite.Bank := ⟨words12,leftEnds12,rightEnds12⟩

def words13 : Nat → (Nat → Nat)
  | 0 => speed208
  | 1 => ExactSmall07.speed93
  | _ => speed208

def leftEnds13 : Nat → Nat
  | 0 => 1987534738
  | 1 => 1994789566
  | _ => 1987534738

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
end Thomson18.Ordered.ExactSmall08
