import T18.OrderedParts.Part120
import T18.OrderedParts.Part121
import T18.OrderedParts.Part122
import T18.OrderedParts.Part123
import T18.OrderedParts.Part124
import T18.OrderedParts.Part125

namespace Thomson18.Ordered.Replay
noncomputable section
open CAP.Enum
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000

def arcAnil : List Job := []
theorem validAnil : Checked arcAnil := fun _ h => nomatch h
def arcA11 := group11 ++ arcAnil
theorem validA11 : Checked arcA11 := join (xs := group11) (ys := arcAnil) ok11 validAnil
def arcA10 := group10 ++ arcA11
theorem validA10 : Checked arcA10 := join (xs := group10) (ys := arcA11) ok10 validA11
def arcA9 := group9 ++ arcA10
theorem validA9 : Checked arcA9 := join (xs := group9) (ys := arcA10) ok9 validA10
def arcA8 := group8 ++ arcA9
theorem validA8 : Checked arcA8 := join (xs := group8) (ys := arcA9) ok8 validA9
def arcA7 := group7 ++ arcA8
theorem validA7 : Checked arcA7 := join (xs := group7) (ys := arcA8) ok7 validA8
def arcA6 := group6 ++ arcA7
theorem validA6 : Checked arcA6 := join (xs := group6) (ys := arcA7) ok6 validA7
def arcA5 := group5 ++ arcA6
theorem validA5 : Checked arcA5 := join (xs := group5) (ys := arcA6) ok5 validA6
def arcA4 := group4 ++ arcA5
theorem validA4 : Checked arcA4 := join (xs := group4) (ys := arcA5) ok4 validA5
def arcA3 := group3 ++ arcA4
theorem validA3 : Checked arcA3 := join (xs := group3) (ys := arcA4) ok3 validA4
def arcA2 := group2 ++ arcA3
theorem validA2 : Checked arcA2 := join (xs := group2) (ys := arcA3) ok2 validA3
def arcA1 := group1 ++ arcA2
theorem validA1 : Checked arcA1 := join (xs := group1) (ys := arcA2) ok1 validA2
def arcA0 := group0 ++ arcA1
theorem validA0 : Checked arcA0 := join (xs := group0) (ys := arcA1) ok0 validA1
def jobsA := arcA0
theorem checkedA : Checked jobsA := validA0
def arcBnil : List Job := []
theorem validBnil : Checked arcBnil := fun _ h => nomatch h
def arcB83 := group83 ++ arcBnil
theorem validB83 : Checked arcB83 := join (xs := group83) (ys := arcBnil) ok83 validBnil
def arcB82 := group82 ++ arcB83
theorem validB82 : Checked arcB82 := join (xs := group82) (ys := arcB83) ok82 validB83
def arcB81 := group81 ++ arcB82
theorem validB81 : Checked arcB81 := join (xs := group81) (ys := arcB82) ok81 validB82
def arcB80 := group80 ++ arcB81
theorem validB80 : Checked arcB80 := join (xs := group80) (ys := arcB81) ok80 validB81
def arcB79 := group79 ++ arcB80
theorem validB79 : Checked arcB79 := join (xs := group79) (ys := arcB80) ok79 validB80
def arcB78 := group78 ++ arcB79
theorem validB78 : Checked arcB78 := join (xs := group78) (ys := arcB79) ok78 validB79
def arcB77 := group77 ++ arcB78
theorem validB77 : Checked arcB77 := join (xs := group77) (ys := arcB78) ok77 validB78
def arcB76 := group76 ++ arcB77
theorem validB76 : Checked arcB76 := join (xs := group76) (ys := arcB77) ok76 validB77
def arcB75 := group75 ++ arcB76
theorem validB75 : Checked arcB75 := join (xs := group75) (ys := arcB76) ok75 validB76
def arcB74 := group74 ++ arcB75
theorem validB74 : Checked arcB74 := join (xs := group74) (ys := arcB75) ok74 validB75
def arcB73 := group73 ++ arcB74
theorem validB73 : Checked arcB73 := join (xs := group73) (ys := arcB74) ok73 validB74
def arcB72 := group72 ++ arcB73
theorem validB72 : Checked arcB72 := join (xs := group72) (ys := arcB73) ok72 validB73
def arcB71 := group71 ++ arcB72
theorem validB71 : Checked arcB71 := join (xs := group71) (ys := arcB72) ok71 validB72
def arcB70 := group70 ++ arcB71
theorem validB70 : Checked arcB70 := join (xs := group70) (ys := arcB71) ok70 validB71
def arcB69 := group69 ++ arcB70
theorem validB69 : Checked arcB69 := join (xs := group69) (ys := arcB70) ok69 validB70
def arcB68 := group68 ++ arcB69
theorem validB68 : Checked arcB68 := join (xs := group68) (ys := arcB69) ok68 validB69
def arcB67 := group67 ++ arcB68
theorem validB67 : Checked arcB67 := join (xs := group67) (ys := arcB68) ok67 validB68
def arcB66 := group66 ++ arcB67
theorem validB66 : Checked arcB66 := join (xs := group66) (ys := arcB67) ok66 validB67
def arcB65 := group65 ++ arcB66
theorem validB65 : Checked arcB65 := join (xs := group65) (ys := arcB66) ok65 validB66
def arcB64 := group64 ++ arcB65
theorem validB64 : Checked arcB64 := join (xs := group64) (ys := arcB65) ok64 validB65
def arcB63 := group63 ++ arcB64
theorem validB63 : Checked arcB63 := join (xs := group63) (ys := arcB64) ok63 validB64
def arcB62 := group62 ++ arcB63
theorem validB62 : Checked arcB62 := join (xs := group62) (ys := arcB63) ok62 validB63
def arcB61 := group61 ++ arcB62
theorem validB61 : Checked arcB61 := join (xs := group61) (ys := arcB62) ok61 validB62
def arcB60 := group60 ++ arcB61
theorem validB60 : Checked arcB60 := join (xs := group60) (ys := arcB61) ok60 validB61
def arcB59 := group59 ++ arcB60
theorem validB59 : Checked arcB59 := join (xs := group59) (ys := arcB60) ok59 validB60
def arcB58 := group58 ++ arcB59
theorem validB58 : Checked arcB58 := join (xs := group58) (ys := arcB59) ok58 validB59
def arcB57 := group57 ++ arcB58
theorem validB57 : Checked arcB57 := join (xs := group57) (ys := arcB58) ok57 validB58
def arcB56 := group56 ++ arcB57
theorem validB56 : Checked arcB56 := join (xs := group56) (ys := arcB57) ok56 validB57
def arcB55 := group55 ++ arcB56
theorem validB55 : Checked arcB55 := join (xs := group55) (ys := arcB56) ok55 validB56
def arcB54 := group54 ++ arcB55
theorem validB54 : Checked arcB54 := join (xs := group54) (ys := arcB55) ok54 validB55
def arcB53 := group53 ++ arcB54
theorem validB53 : Checked arcB53 := join (xs := group53) (ys := arcB54) ok53 validB54
def arcB52 := group52 ++ arcB53
theorem validB52 : Checked arcB52 := join (xs := group52) (ys := arcB53) ok52 validB53
def arcB51 := group51 ++ arcB52
theorem validB51 : Checked arcB51 := join (xs := group51) (ys := arcB52) ok51 validB52
def arcB50 := group50 ++ arcB51
theorem validB50 : Checked arcB50 := join (xs := group50) (ys := arcB51) ok50 validB51
def arcB49 := group49 ++ arcB50
theorem validB49 : Checked arcB49 := join (xs := group49) (ys := arcB50) ok49 validB50
def arcB48 := group48 ++ arcB49
theorem validB48 : Checked arcB48 := join (xs := group48) (ys := arcB49) ok48 validB49
def arcB47 := group47 ++ arcB48
theorem validB47 : Checked arcB47 := join (xs := group47) (ys := arcB48) ok47 validB48
def arcB46 := group46 ++ arcB47
theorem validB46 : Checked arcB46 := join (xs := group46) (ys := arcB47) ok46 validB47
def arcB45 := group45 ++ arcB46
theorem validB45 : Checked arcB45 := join (xs := group45) (ys := arcB46) ok45 validB46
def arcB44 := group44 ++ arcB45
theorem validB44 : Checked arcB44 := join (xs := group44) (ys := arcB45) ok44 validB45
def arcB43 := group43 ++ arcB44
theorem validB43 : Checked arcB43 := join (xs := group43) (ys := arcB44) ok43 validB44
def arcB42 := group42 ++ arcB43
theorem validB42 : Checked arcB42 := join (xs := group42) (ys := arcB43) ok42 validB43
def arcB41 := group41 ++ arcB42
theorem validB41 : Checked arcB41 := join (xs := group41) (ys := arcB42) ok41 validB42
def arcB40 := group40 ++ arcB41
theorem validB40 : Checked arcB40 := join (xs := group40) (ys := arcB41) ok40 validB41
def arcB39 := group39 ++ arcB40
theorem validB39 : Checked arcB39 := join (xs := group39) (ys := arcB40) ok39 validB40
def arcB38 := group38 ++ arcB39
theorem validB38 : Checked arcB38 := join (xs := group38) (ys := arcB39) ok38 validB39
def arcB37 := group37 ++ arcB38
theorem validB37 : Checked arcB37 := join (xs := group37) (ys := arcB38) ok37 validB38
def arcB36 := group36 ++ arcB37
theorem validB36 : Checked arcB36 := join (xs := group36) (ys := arcB37) ok36 validB37
def arcB35 := group35 ++ arcB36
theorem validB35 : Checked arcB35 := join (xs := group35) (ys := arcB36) ok35 validB36
def arcB34 := group34 ++ arcB35
theorem validB34 : Checked arcB34 := join (xs := group34) (ys := arcB35) ok34 validB35
def arcB33 := group33 ++ arcB34
theorem validB33 : Checked arcB33 := join (xs := group33) (ys := arcB34) ok33 validB34
def arcB32 := group32 ++ arcB33
theorem validB32 : Checked arcB32 := join (xs := group32) (ys := arcB33) ok32 validB33
def arcB31 := group31 ++ arcB32
theorem validB31 : Checked arcB31 := join (xs := group31) (ys := arcB32) ok31 validB32
def arcB30 := group30 ++ arcB31
theorem validB30 : Checked arcB30 := join (xs := group30) (ys := arcB31) ok30 validB31
def arcB29 := group29 ++ arcB30
theorem validB29 : Checked arcB29 := join (xs := group29) (ys := arcB30) ok29 validB30
def arcB28 := group28 ++ arcB29
theorem validB28 : Checked arcB28 := join (xs := group28) (ys := arcB29) ok28 validB29
def arcB27 := group27 ++ arcB28
theorem validB27 : Checked arcB27 := join (xs := group27) (ys := arcB28) ok27 validB28
def arcB26 := group26 ++ arcB27
theorem validB26 : Checked arcB26 := join (xs := group26) (ys := arcB27) ok26 validB27
def arcB25 := group25 ++ arcB26
theorem validB25 : Checked arcB25 := join (xs := group25) (ys := arcB26) ok25 validB26
def arcB24 := group24 ++ arcB25
theorem validB24 : Checked arcB24 := join (xs := group24) (ys := arcB25) ok24 validB25
def arcB23 := group23 ++ arcB24
theorem validB23 : Checked arcB23 := join (xs := group23) (ys := arcB24) ok23 validB24
def arcB22 := group22 ++ arcB23
theorem validB22 : Checked arcB22 := join (xs := group22) (ys := arcB23) ok22 validB23
def arcB21 := group21 ++ arcB22
theorem validB21 : Checked arcB21 := join (xs := group21) (ys := arcB22) ok21 validB22
def arcB20 := group20 ++ arcB21
theorem validB20 : Checked arcB20 := join (xs := group20) (ys := arcB21) ok20 validB21
def arcB19 := group19 ++ arcB20
theorem validB19 : Checked arcB19 := join (xs := group19) (ys := arcB20) ok19 validB20
def arcB18 := group18 ++ arcB19
theorem validB18 : Checked arcB18 := join (xs := group18) (ys := arcB19) ok18 validB19
def arcB17 := group17 ++ arcB18
theorem validB17 : Checked arcB17 := join (xs := group17) (ys := arcB18) ok17 validB18
def arcB16 := group16 ++ arcB17
theorem validB16 : Checked arcB16 := join (xs := group16) (ys := arcB17) ok16 validB17
def arcB15 := group15 ++ arcB16
theorem validB15 : Checked arcB15 := join (xs := group15) (ys := arcB16) ok15 validB16
def arcB14 := group14 ++ arcB15
theorem validB14 : Checked arcB14 := join (xs := group14) (ys := arcB15) ok14 validB15
def arcB13 := group13 ++ arcB14
theorem validB13 : Checked arcB13 := join (xs := group13) (ys := arcB14) ok13 validB14
def arcB12 := group12 ++ arcB13
theorem validB12 : Checked arcB12 := join (xs := group12) (ys := arcB13) ok12 validB13
def jobsB := arcB12
theorem checkedB : Checked jobsB := validB12

end
end Thomson18.Ordered.Replay
