import T18.OrderedBatch
import T18.OrderedSmall11Table00
import T18.OrderedNorthTable01
import T18.OrderedPrimeTable04
import T18.OrderedSmall05Table02
import T18.OrderedSmall07Table04
import T18.OrderedSmall08Table04
import T18.OrderedSmall09Table04
import T18.OrderedSmall10Table03
import T18.OrderedWestTable01

namespace Thomson18.Ordered.ExactSmall11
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
  | 4 => ExactPrime.speed4
  | 5 => ExactPrime.speed5
  | 6 => ExactPrime.speed6
  | 7 => ExactPrime.speed7
  | 8 => ExactPrime.speed8
  | 9 => ExactPrime.speed9
  | 10 => ExactPrime.speed10
  | 11 => ExactPrime.speed11
  | 12 => ExactPrime.speed12
  | 13 => ExactPrime.speed13
  | 14 => ExactPrime.speed14
  | 15 => ExactPrime.speed15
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
  | 14 => 755077792
  | 15 => 755077792
  | _ => 715541752

def rightEnds0 : Nat → Nat
  | 0 => 953784915
  | 1 => 978624374
  | 2 => 981786702
  | 3 => 993505037
  | 4 => 999852822
  | 5 => 1024648783
  | 6 => 1029516940
  | 7 => 1044098881
  | 8 => 1048808849
  | 9 => 1066726361
  | 10 => 1069535006
  | 11 => 1073802710
  | 12 => 1080301930
  | 13 => 1122497217
  | 14 => 1109117881
  | 15 => 1122497217
  | _ => 953784915
def page0 : Lite.Bank := ⟨words0,leftEnds0,rightEnds0⟩

def words1 : Nat → (Nat → Nat)
  | 0 => ExactNorth.speed19
  | 1 => ExactPrime.speed16
  | 2 => ExactPrime.speed17
  | 3 => ExactNorth.speed21
  | 4 => ExactPrime.speed18
  | 5 => ExactSmall07.speed20
  | 6 => ExactSmall07.speed21
  | 7 => ExactSmall09.speed30
  | 8 => ExactSmall07.speed24
  | 9 => ExactWest.speed24
  | 10 => ExactNorth.speed23
  | 11 => ExactPrime.speed19
  | 12 => ExactPrime.speed20
  | 13 => ExactPrime.speed21
  | 14 => ExactSmall07.speed34
  | 15 => ExactSmall07.speed35
  | _ => ExactNorth.speed19

def leftEnds1 : Nat → Nat
  | 0 => 886103352
  | 1 => 948683298
  | 2 => 1122497216
  | 3 => 1122497216
  | 4 => 1122497216
  | 5 => 1122497216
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
  | _ => 886103352

def rightEnds1 : Nat → Nat
  | 0 => 1122497217
  | 1 => 1122497217
  | 2 => 1326649917
  | 3 => 1359541321
  | 4 => 1480938606
  | 5 => 1836305626
  | 6 => 1147714424
  | 7 => 1241799459
  | 8 => 1280884048
  | 9 => 1326649917
  | 10 => 1405828085
  | 11 => 1480938606
  | 12 => 1514324653
  | 13 => 1586583877
  | 14 => 1827487514
  | 15 => 1836305626
  | _ => 1122497217
def page1 : Lite.Bank := ⟨words1,leftEnds1,rightEnds1⟩

def words2 : Nat → (Nat → Nat)
  | 0 => ExactPrime.speed22
  | 1 => ExactPrime.speed23
  | 2 => ExactSmall10.speed73
  | 3 => ExactSmall07.speed41
  | 4 => ExactPrime.speed24
  | 5 => ExactPrime.speed25
  | 6 => ExactPrime.speed26
  | 7 => ExactPrime.speed27
  | 8 => ExactPrime.speed28
  | 9 => ExactPrime.speed29
  | 10 => ExactPrime.speed31
  | 11 => ExactPrime.speed32
  | 12 => ExactPrime.speed33
  | 13 => ExactPrime.speed34
  | 14 => ExactSmall09.speed107
  | 15 => ExactSmall07.speed63
  | _ => ExactPrime.speed22

def leftEnds2 : Nat → Nat
  | 0 => 1147714423
  | 1 => 1209159168
  | 2 => 1224744871
  | 3 => 1224744871
  | 4 => 1241799458
  | 5 => 1241799458
  | 6 => 1255669225
  | 7 => 1294088074
  | 8 => 1294088074
  | 9 => 1314085555
  | 10 => 1344180362
  | 11 => 1344180362
  | 12 => 1430652642
  | 13 => 1465184965
  | 14 => 1536229149
  | 15 => 1536229149
  | _ => 1147714423

def rightEnds2 : Nat → Nat
  | 0 => 1586583877
  | 1 => 1655918445
  | 2 => 1391677759
  | 3 => 1858063509
  | 4 => 1655918445
  | 5 => 1685842785
  | 6 => 1666344864
  | 7 => 1695483396
  | 8 => 1713086088
  | 9 => 1734018699
  | 10 => 1734018699
  | 11 => 1756935073
  | 12 => 1829417116
  | 13 => 1829417116
  | 14 => 1645081864
  | 15 => 1680246680
  | _ => 1586583877
def page2 : Lite.Bank := ⟨words2,leftEnds2,rightEnds2⟩

def words3 : Nat → (Nat → Nat)
  | 0 => ExactSmall07.speed64
  | 1 => ExactPrime.speed35
  | 2 => ExactPrime.speed36
  | 3 => ExactPrime.speed37
  | 4 => ExactSmall05.speed144
  | 5 => ExactPrime.speed38
  | 6 => speed54
  | 7 => ExactPrime.speed39
  | 8 => ExactPrime.speed40
  | 9 => ExactPrime.speed41
  | 10 => ExactPrime.speed42
  | 11 => ExactSmall10.speed162
  | 12 => ExactSmall08.speed150
  | 13 => ExactSmall07.speed77
  | 14 => ExactSmall10.speed169
  | 15 => ExactSmall08.speed155
  | _ => ExactSmall07.speed64

def leftEnds3 : Nat → Nat
  | 0 => 1536229149
  | 1 => 1536229149
  | 2 => 1536229149
  | 3 => 1536229149
  | 4 => 1536229149
  | 5 => 1565980311
  | 6 => 1586583876
  | 7 => 1627972461
  | 8 => 1658401138
  | 9 => 1666868604
  | 10 => 1684770294
  | 11 => 1692113588
  | 12 => 1695483395
  | 13 => 1715245141
  | 14 => 1718343738
  | 15 => 1728775272
  | _ => 1536229149

def rightEnds3 : Nat → Nat
  | 0 => 1683800884
  | 1 => 1829417116
  | 2 => 1856547060
  | 3 => 1869964434
  | 4 => 2000000001
  | 5 => 1858063509
  | 6 => 1836305626
  | 7 => 1987534739
  | 8 => 1987534739
  | 9 => 2000000001
  | 10 => 2000000001
  | 11 => 1836305626
  | 12 => 1836305626
  | 13 => 1836305626
  | 14 => 1836305626
  | 15 => 1836305626
  | _ => 1683800884
def page3 : Lite.Bank := ⟨words3,leftEnds3,rightEnds3⟩

def words4 : Nat → (Nat → Nat)
  | 0 => ExactNorth.speed55
  | 1 => ExactNorth.speed56
  | 2 => speed66
  | 3 => ExactPrime.speed44
  | 4 => ExactPrime.speed45
  | 5 => ExactPrime.speed46
  | 6 => ExactPrime.speed47
  | 7 => ExactPrime.speed48
  | 8 => ExactPrime.speed49
  | 9 => ExactPrime.speed50
  | 10 => ExactPrime.speed51
  | 11 => ExactPrime.speed52
  | 12 => ExactPrime.speed53
  | 13 => ExactPrime.speed54
  | 14 => ExactSmall07.speed92
  | 15 => ExactSmall08.speed208
  | _ => ExactNorth.speed55

def leftEnds4 : Nat → Nat
  | 0 => 1800341329
  | 1 => 1802549698
  | 2 => 1810299813
  | 3 => 1816590212
  | 4 => 1823521018
  | 5 => 1825713258
  | 6 => 1827566688
  | 7 => 1833353598
  | 8 => 1849656428
  | 9 => 1849656428
  | 10 => 1858627665
  | 11 => 1859888549
  | 12 => 1877364322
  | 13 => 1907878402
  | 14 => 1985252856
  | 15 => 1987534738
  | _ => 1800341329

def rightEnds4 : Nat → Nat
  | 0 => 1985252857
  | 1 => 1994789567
  | 2 => 1817466758
  | 3 => 1985252857
  | 4 => 1985252857
  | 5 => 1985252857
  | 6 => 1994789567
  | 7 => 1994789567
  | 8 => 1985252857
  | 9 => 2000000001
  | 10 => 2000000001
  | 11 => 1994789567
  | 12 => 2000000001
  | 13 => 2000000001
  | 14 => 2000000001
  | 15 => 2000000001
  | _ => 1985252857
def page4 : Lite.Bank := ⟨words4,leftEnds4,rightEnds4⟩

def words5 : Nat → (Nat → Nat)
  | 0 => ExactSmall07.speed93
  | 1 => speed81
  | _ => ExactSmall07.speed93

def leftEnds5 : Nat → Nat
  | 0 => 1994789566
  | 1 => 1995301707
  | _ => 1994789566

def rightEnds5 : Nat → Nat
  | 0 => 2000000001
  | 1 => 2000000001
  | _ => 2000000001
def page5 : Lite.Bank := ⟨words5,leftEnds5,rightEnds5⟩
def bankPage : Nat → Lite.Bank
  | 0 => page0
  | 1 => page1
  | 2 => page2
  | 3 => page3
  | 4 => page4
  | 5 => page5
  | _ => page0

def bank : Lite.Bank where
  words i := (bankPage (Nat.shiftRight i 4)).words (Nat.land i 15)
  lo i := (bankPage (Nat.shiftRight i 4)).lo (Nat.land i 15)
  hi i := (bankPage (Nat.shiftRight i 4)).hi (Nat.land i 15)

end
end Thomson18.Ordered.ExactSmall11
