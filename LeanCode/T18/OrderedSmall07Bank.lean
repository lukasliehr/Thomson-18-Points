import T18.OrderedBatch
import T18.OrderedSmall07Table04
import T18.OrderedBroadTable04
import T18.OrderedPrimeTable04
import T18.OrderedSmall05Table02
import T18.OrderedSmall06Table02
import T18.OrderedUpperTable05

namespace Thomson18.Ordered.ExactSmall07
noncomputable section
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 30000

/- Route the table byte by its upper and lower nibbles. -/

def words0 : Nat → (Nat → Nat)
  | 0 => ExactPrime.speed2
  | 1 => ExactPrime.speed3
  | 2 => ExactBroad.speed9
  | 3 => ExactSmall05.speed17
  | 4 => ExactSmall05.speed20
  | 5 => ExactPrime.speed7
  | 6 => ExactPrime.speed8
  | 7 => ExactPrime.speed13
  | 8 => ExactPrime.speed15
  | 9 => ExactSmall06.speed46
  | 10 => speed10
  | 11 => speed11
  | 12 => speed12
  | 13 => speed13
  | 14 => ExactSmall06.speed53
  | 15 => ExactSmall05.speed51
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
  | 8 => 755077792
  | 9 => 982703243
  | 10 => 1004841113
  | 11 => 1022597508
  | 12 => 1032426814
  | 13 => 1066632862
  | 14 => 1071403345
  | 15 => 1073802709
  | _ => 715541752

def rightEnds0 : Nat → Nat
  | 0 => 981786702
  | 1 => 993505037
  | 2 => 1022597509
  | 3 => 1032426815
  | 4 => 1035882358
  | 5 => 1044098881
  | 6 => 1048808849
  | 7 => 1122497217
  | 8 => 1122497217
  | 9 => 1022597509
  | 10 => 1048808849
  | 11 => 1122497217
  | 12 => 1122497217
  | 13 => 1122497217
  | 14 => 1122497217
  | 15 => 1122497217
  | _ => 981786702
def page0 : Lite.Bank := ⟨words0,leftEnds0,rightEnds0⟩

def words1 : Nat → (Nat → Nat)
  | 0 => speed16
  | 1 => ExactSmall05.speed57
  | 2 => ExactPrime.speed18
  | 3 => speed19
  | 4 => speed20
  | 5 => speed21
  | 6 => speed22
  | 7 => speed23
  | 8 => speed24
  | 9 => ExactPrime.speed19
  | 10 => speed26
  | 11 => ExactPrime.speed21
  | 12 => speed28
  | 13 => speed29
  | 14 => ExactUpper.speed42
  | 15 => speed31
  | _ => speed16

def leftEnds1 : Nat → Nat
  | 0 => 1083578549
  | 1 => 1122497216
  | 2 => 1122497216
  | 3 => 1122497216
  | 4 => 1122497216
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
  | _ => 1083578549

def rightEnds1 : Nat → Nat
  | 0 => 1122497217
  | 1 => 1432603436
  | 2 => 1480938606
  | 3 => 1531397778
  | 4 => 1836305626
  | 5 => 1147714424
  | 6 => 1222564495
  | 7 => 1255669226
  | 8 => 1280884048
  | 9 => 1480938606
  | 10 => 1531397778
  | 11 => 1586583877
  | 12 => 1590989755
  | 13 => 1603855543
  | 14 => 1655918445
  | 15 => 1658064882
  | _ => 1122497217
def page1 : Lite.Bank := ⟨words1,leftEnds1,rightEnds1⟩

def words2 : Nat → (Nat → Nat)
  | 0 => speed32
  | 1 => speed33
  | 2 => speed34
  | 3 => speed35
  | 4 => ExactPrime.speed22
  | 5 => speed37
  | 6 => speed38
  | 7 => speed39
  | 8 => speed40
  | 9 => speed41
  | 10 => ExactPrime.speed24
  | 11 => ExactUpper.speed50
  | 12 => ExactPrime.speed26
  | 13 => speed45
  | 14 => ExactPrime.speed27
  | 15 => ExactBroad.speed56
  | _ => speed32

def leftEnds2 : Nat → Nat
  | 0 => 1140175425
  | 1 => 1140175425
  | 2 => 1140175425
  | 3 => 1140175425
  | 4 => 1147714423
  | 5 => 1147714423
  | 6 => 1147714423
  | 7 => 1224744871
  | 8 => 1224744871
  | 9 => 1224744871
  | 10 => 1241799458
  | 11 => 1241799458
  | 12 => 1255669225
  | 13 => 1255669225
  | 14 => 1294088074
  | 15 => 1294088074
  | _ => 1140175425

def rightEnds2 : Nat → Nat
  | 0 => 1695483396
  | 1 => 1734018699
  | 2 => 1827487514
  | 3 => 1836305626
  | 4 => 1586583877
  | 5 => 1590989755
  | 6 => 1692113589
  | 7 => 1734018699
  | 8 => 1829417116
  | 9 => 1858063509
  | 10 => 1655918445
  | 11 => 1715245142
  | 12 => 1666344864
  | 13 => 1718343739
  | 14 => 1695483396
  | 15 => 1728775273
  | _ => 1695483396
def page2 : Lite.Bank := ⟨words2,leftEnds2,rightEnds2⟩

def words3 : Nat → (Nat → Nat)
  | 0 => speed48
  | 1 => ExactBroad.speed63
  | 2 => ExactSmall06.speed109
  | 3 => ExactSmall05.speed111
  | 4 => ExactPrime.speed31
  | 5 => ExactSmall05.speed117
  | 6 => ExactSmall05.speed118
  | 7 => ExactUpper.speed65
  | 8 => ExactPrime.speed34
  | 9 => ExactBroad.speed77
  | 10 => ExactUpper.speed71
  | 11 => speed59
  | 12 => ExactSmall06.speed135
  | 13 => speed61
  | 14 => speed62
  | 15 => speed63
  | _ => speed48

def leftEnds3 : Nat → Nat
  | 0 => 1294088074
  | 1 => 1298776673
  | 2 => 1344160326
  | 3 => 1344160326
  | 4 => 1344180362
  | 5 => 1344180362
  | 6 => 1391677758
  | 7 => 1391677758
  | 8 => 1465184965
  | 9 => 1465184965
  | 10 => 1465706087
  | 11 => 1508758629
  | 12 => 1536229149
  | 13 => 1536229149
  | 14 => 1536229149
  | 15 => 1536229149
  | _ => 1294088074

def rightEnds3 : Nat → Nat
  | 0 => 1858063509
  | 1 => 1734018699
  | 2 => 1412362201
  | 3 => 1829417116
  | 4 => 1734018699
  | 5 => 1858063509
  | 6 => 1448712182
  | 7 => 1829417116
  | 8 => 1829417116
  | 9 => 1858063509
  | 10 => 1858063509
  | 11 => 1603855543
  | 12 => 1605132688
  | 13 => 1654826561
  | 14 => 1658401139
  | 15 => 1680246680
  | _ => 1858063509
def page3 : Lite.Bank := ⟨words3,leftEnds3,rightEnds3⟩

def words4 : Nat → (Nat → Nat)
  | 0 => speed64
  | 1 => ExactSmall05.speed140
  | 2 => ExactUpper.speed79
  | 3 => ExactSmall05.speed144
  | 4 => speed68
  | 5 => speed69
  | 6 => speed70
  | 7 => ExactPrime.speed40
  | 8 => speed72
  | 9 => speed73
  | 10 => speed74
  | 11 => speed75
  | 12 => ExactPrime.speed42
  | 13 => speed77
  | 14 => ExactSmall06.speed166
  | 15 => ExactSmall05.speed167
  | _ => speed64

def leftEnds4 : Nat → Nat
  | 0 => 1536229149
  | 1 => 1536229149
  | 2 => 1536229149
  | 3 => 1536229149
  | 4 => 1635007155
  | 5 => 1645081863
  | 6 => 1654826560
  | 7 => 1658401138
  | 8 => 1680246679
  | 9 => 1680246679
  | 10 => 1683800883
  | 11 => 1683800883
  | 12 => 1684770294
  | 13 => 1715245141
  | 14 => 1767265940
  | 15 => 1767265940
  | _ => 1536229149

def rightEnds4 : Nat → Nat
  | 0 => 1683800884
  | 1 => 1886999466
  | 2 => 1987534739
  | 3 => 2000000001
  | 4 => 1692113589
  | 5 => 1987534739
  | 6 => 2000000001
  | 7 => 1987534739
  | 8 => 1730672963
  | 9 => 1985252857
  | 10 => 1735276755
  | 11 => 1994789567
  | 12 => 2000000001
  | 13 => 1836305626
  | 14 => 1798674208
  | 15 => 1985252857
  | _ => 1683800884
def page4 : Lite.Bank := ⟨words4,leftEnds4,rightEnds4⟩

def words5 : Nat → (Nat → Nat)
  | 0 => speed80
  | 1 => speed81
  | 2 => speed82
  | 3 => speed83
  | 4 => speed84
  | 5 => ExactBroad.speed103
  | 6 => speed86
  | 7 => ExactSmall06.speed179
  | 8 => speed88
  | 9 => speed89
  | 10 => speed90
  | 11 => ExactPrime.speed50
  | 12 => speed92
  | 13 => speed93
  | _ => speed80

def leftEnds5 : Nat → Nat
  | 0 => 1767265940
  | 1 => 1773467060
  | 2 => 1773467060
  | 3 => 1773467060
  | 4 => 1792343939
  | 5 => 1792343939
  | 6 => 1793506047
  | 7 => 1800783398
  | 8 => 1818790807
  | 9 => 1818790807
  | 10 => 1829417115
  | 11 => 1849656428
  | 12 => 1985252856
  | 13 => 1994789566
  | _ => 1767265940

def rightEnds5 : Nat → Nat
  | 0 => 2000000001
  | 1 => 1805321417
  | 2 => 1994789567
  | 3 => 2000000001
  | 4 => 1826608004
  | 5 => 2000000001
  | 6 => 1858063509
  | 7 => 1858063509
  | 8 => 1856340487
  | 9 => 2000000001
  | 10 => 1858063509
  | 11 => 2000000001
  | 12 => 2000000001
  | 13 => 2000000001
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
end Thomson18.Ordered.ExactSmall07
