import T18.LeafJobs.B000
import T18.LeafJobs.B001
import T18.LeafJobs.B002
import T18.LeafJobs.B003
import T18.LeafJobs.B004
import T18.LeafJobs.B005
import T18.LeafJobs.B006
import T18.LeafJobs.B007
import T18.LeafJobs.B008
import T18.LeafJobs.B009
import T18.LeafJobs.B010
import T18.LeafJobs.B011
import T18.LeafJobs.B012
import T18.LeafJobs.B013
import T18.LeafJobs.B014
import T18.LeafJobs.B015
import T18.LeafJobs.B016
import T18.LeafJobs.B017
import T18.LeafJobs.B018
import T18.LeafJobs.B019
import T18.LeafJobs.B020
import T18.LeafJobs.B021
import T18.LeafJobs.B022
import T18.LeafJobs.B023
import T18.LeafJobs.B024
import T18.LeafJobs.B025
import T18.LeafJobs.B026
import T18.LeafJobs.B027
import T18.LeafJobs.B028
import T18.LeafJobs.B029
import T18.LeafJobs.B030
import T18.LeafJobs.B031
import T18.LeafJobs.B032
import T18.LeafJobs.B033
import T18.LeafJobs.B034
import T18.LeafJobs.B035
import T18.LeafJobs.B036
import T18.LeafJobs.B037
import T18.LeafJobs.B038
import T18.LeafJobs.B039
import T18.LeafJobs.B040
import T18.LeafJobs.B041
import T18.LeafJobs.B042
import T18.LeafJobs.B043
import T18.LeafJobs.B044
import T18.LeafJobs.B045
import T18.LeafJobs.B046
import T18.LeafJobs.B047
import T18.LeafJobs.B048
import T18.LeafJobs.B049
import T18.LeafJobs.B050
import T18.LeafJobs.B051
import T18.LeafJobs.B052
import T18.LeafJobs.B053
import T18.LeafJobs.B054
import T18.LeafJobs.B055
import T18.LeafJobs.B056
import T18.LeafJobs.B057
import T18.LeafJobs.B058
import T18.LeafJobs.B059
import T18.LeafJobs.B060
import T18.LeafJobs.B061
import T18.LeafJobs.B062
import T18.LeafJobs.B063
import T18.LeafJobs.B064
import T18.LeafJobs.B065
import T18.LeafJobs.B066
import T18.LeafJobs.B067
import T18.LeafJobs.B068
import T18.LeafJobs.B069
import T18.LeafJobs.B070
import T18.LeafJobs.B071
import T18.LeafJobs.B072
import T18.LeafJobs.B073
import T18.LeafJobs.B074
import T18.LeafJobs.B075
import T18.LeafJobs.B076
import T18.LeafJobs.B077
import T18.LeafJobs.B078
import T18.LeafJobs.B079
namespace Thomson18.Leaf.Lite.Joined80
noncomputable section
noncomputable def xs80 : List Record := []
theorem h80 : Covered xs80 := fun _ h => nomatch h
noncomputable def xs79 := B079.batch ++ xs80
theorem h79 : Covered xs79 := append (rs := B079.batch) (ss := xs80) B079.paid h80
noncomputable def xs78 := B078.batch ++ xs79
theorem h78 : Covered xs78 := append (rs := B078.batch) (ss := xs79) B078.paid h79
noncomputable def xs77 := B077.batch ++ xs78
theorem h77 : Covered xs77 := append (rs := B077.batch) (ss := xs78) B077.paid h78
noncomputable def xs76 := B076.batch ++ xs77
theorem h76 : Covered xs76 := append (rs := B076.batch) (ss := xs77) B076.paid h77
noncomputable def xs75 := B075.batch ++ xs76
theorem h75 : Covered xs75 := append (rs := B075.batch) (ss := xs76) B075.paid h76
noncomputable def xs74 := B074.batch ++ xs75
theorem h74 : Covered xs74 := append (rs := B074.batch) (ss := xs75) B074.paid h75
noncomputable def xs73 := B073.batch ++ xs74
theorem h73 : Covered xs73 := append (rs := B073.batch) (ss := xs74) B073.paid h74
noncomputable def xs72 := B072.batch ++ xs73
theorem h72 : Covered xs72 := append (rs := B072.batch) (ss := xs73) B072.paid h73
noncomputable def xs71 := B071.batch ++ xs72
theorem h71 : Covered xs71 := append (rs := B071.batch) (ss := xs72) B071.paid h72
noncomputable def xs70 := B070.batch ++ xs71
theorem h70 : Covered xs70 := append (rs := B070.batch) (ss := xs71) B070.paid h71
noncomputable def xs69 := B069.batch ++ xs70
theorem h69 : Covered xs69 := append (rs := B069.batch) (ss := xs70) B069.paid h70
noncomputable def xs68 := B068.batch ++ xs69
theorem h68 : Covered xs68 := append (rs := B068.batch) (ss := xs69) B068.paid h69
noncomputable def xs67 := B067.batch ++ xs68
theorem h67 : Covered xs67 := append (rs := B067.batch) (ss := xs68) B067.paid h68
noncomputable def xs66 := B066.batch ++ xs67
theorem h66 : Covered xs66 := append (rs := B066.batch) (ss := xs67) B066.paid h67
noncomputable def xs65 := B065.batch ++ xs66
theorem h65 : Covered xs65 := append (rs := B065.batch) (ss := xs66) B065.paid h66
noncomputable def xs64 := B064.batch ++ xs65
theorem h64 : Covered xs64 := append (rs := B064.batch) (ss := xs65) B064.paid h65
noncomputable def xs63 := B063.batch ++ xs64
theorem h63 : Covered xs63 := append (rs := B063.batch) (ss := xs64) B063.paid h64
noncomputable def xs62 := B062.batch ++ xs63
theorem h62 : Covered xs62 := append (rs := B062.batch) (ss := xs63) B062.paid h63
noncomputable def xs61 := B061.batch ++ xs62
theorem h61 : Covered xs61 := append (rs := B061.batch) (ss := xs62) B061.paid h62
noncomputable def xs60 := B060.batch ++ xs61
theorem h60 : Covered xs60 := append (rs := B060.batch) (ss := xs61) B060.paid h61
noncomputable def xs59 := B059.batch ++ xs60
theorem h59 : Covered xs59 := append (rs := B059.batch) (ss := xs60) B059.paid h60
noncomputable def xs58 := B058.batch ++ xs59
theorem h58 : Covered xs58 := append (rs := B058.batch) (ss := xs59) B058.paid h59
noncomputable def xs57 := B057.batch ++ xs58
theorem h57 : Covered xs57 := append (rs := B057.batch) (ss := xs58) B057.paid h58
noncomputable def xs56 := B056.batch ++ xs57
theorem h56 : Covered xs56 := append (rs := B056.batch) (ss := xs57) B056.paid h57
noncomputable def xs55 := B055.batch ++ xs56
theorem h55 : Covered xs55 := append (rs := B055.batch) (ss := xs56) B055.paid h56
noncomputable def xs54 := B054.batch ++ xs55
theorem h54 : Covered xs54 := append (rs := B054.batch) (ss := xs55) B054.paid h55
noncomputable def xs53 := B053.batch ++ xs54
theorem h53 : Covered xs53 := append (rs := B053.batch) (ss := xs54) B053.paid h54
noncomputable def xs52 := B052.batch ++ xs53
theorem h52 : Covered xs52 := append (rs := B052.batch) (ss := xs53) B052.paid h53
noncomputable def xs51 := B051.batch ++ xs52
theorem h51 : Covered xs51 := append (rs := B051.batch) (ss := xs52) B051.paid h52
noncomputable def xs50 := B050.batch ++ xs51
theorem h50 : Covered xs50 := append (rs := B050.batch) (ss := xs51) B050.paid h51
noncomputable def xs49 := B049.batch ++ xs50
theorem h49 : Covered xs49 := append (rs := B049.batch) (ss := xs50) B049.paid h50
noncomputable def xs48 := B048.batch ++ xs49
theorem h48 : Covered xs48 := append (rs := B048.batch) (ss := xs49) B048.paid h49
noncomputable def xs47 := B047.batch ++ xs48
theorem h47 : Covered xs47 := append (rs := B047.batch) (ss := xs48) B047.paid h48
noncomputable def xs46 := B046.batch ++ xs47
theorem h46 : Covered xs46 := append (rs := B046.batch) (ss := xs47) B046.paid h47
noncomputable def xs45 := B045.batch ++ xs46
theorem h45 : Covered xs45 := append (rs := B045.batch) (ss := xs46) B045.paid h46
noncomputable def xs44 := B044.batch ++ xs45
theorem h44 : Covered xs44 := append (rs := B044.batch) (ss := xs45) B044.paid h45
noncomputable def xs43 := B043.batch ++ xs44
theorem h43 : Covered xs43 := append (rs := B043.batch) (ss := xs44) B043.paid h44
noncomputable def xs42 := B042.batch ++ xs43
theorem h42 : Covered xs42 := append (rs := B042.batch) (ss := xs43) B042.paid h43
noncomputable def xs41 := B041.batch ++ xs42
theorem h41 : Covered xs41 := append (rs := B041.batch) (ss := xs42) B041.paid h42
noncomputable def xs40 := B040.batch ++ xs41
theorem h40 : Covered xs40 := append (rs := B040.batch) (ss := xs41) B040.paid h41
noncomputable def xs39 := B039.batch ++ xs40
theorem h39 : Covered xs39 := append (rs := B039.batch) (ss := xs40) B039.paid h40
noncomputable def xs38 := B038.batch ++ xs39
theorem h38 : Covered xs38 := append (rs := B038.batch) (ss := xs39) B038.paid h39
noncomputable def xs37 := B037.batch ++ xs38
theorem h37 : Covered xs37 := append (rs := B037.batch) (ss := xs38) B037.paid h38
noncomputable def xs36 := B036.batch ++ xs37
theorem h36 : Covered xs36 := append (rs := B036.batch) (ss := xs37) B036.paid h37
noncomputable def xs35 := B035.batch ++ xs36
theorem h35 : Covered xs35 := append (rs := B035.batch) (ss := xs36) B035.paid h36
noncomputable def xs34 := B034.batch ++ xs35
theorem h34 : Covered xs34 := append (rs := B034.batch) (ss := xs35) B034.paid h35
noncomputable def xs33 := B033.batch ++ xs34
theorem h33 : Covered xs33 := append (rs := B033.batch) (ss := xs34) B033.paid h34
noncomputable def xs32 := B032.batch ++ xs33
theorem h32 : Covered xs32 := append (rs := B032.batch) (ss := xs33) B032.paid h33
noncomputable def xs31 := B031.batch ++ xs32
theorem h31 : Covered xs31 := append (rs := B031.batch) (ss := xs32) B031.paid h32
noncomputable def xs30 := B030.batch ++ xs31
theorem h30 : Covered xs30 := append (rs := B030.batch) (ss := xs31) B030.paid h31
noncomputable def xs29 := B029.batch ++ xs30
theorem h29 : Covered xs29 := append (rs := B029.batch) (ss := xs30) B029.paid h30
noncomputable def xs28 := B028.batch ++ xs29
theorem h28 : Covered xs28 := append (rs := B028.batch) (ss := xs29) B028.paid h29
noncomputable def xs27 := B027.batch ++ xs28
theorem h27 : Covered xs27 := append (rs := B027.batch) (ss := xs28) B027.paid h28
noncomputable def xs26 := B026.batch ++ xs27
theorem h26 : Covered xs26 := append (rs := B026.batch) (ss := xs27) B026.paid h27
noncomputable def xs25 := B025.batch ++ xs26
theorem h25 : Covered xs25 := append (rs := B025.batch) (ss := xs26) B025.paid h26
noncomputable def xs24 := B024.batch ++ xs25
theorem h24 : Covered xs24 := append (rs := B024.batch) (ss := xs25) B024.paid h25
noncomputable def xs23 := B023.batch ++ xs24
theorem h23 : Covered xs23 := append (rs := B023.batch) (ss := xs24) B023.paid h24
noncomputable def xs22 := B022.batch ++ xs23
theorem h22 : Covered xs22 := append (rs := B022.batch) (ss := xs23) B022.paid h23
noncomputable def xs21 := B021.batch ++ xs22
theorem h21 : Covered xs21 := append (rs := B021.batch) (ss := xs22) B021.paid h22
noncomputable def xs20 := B020.batch ++ xs21
theorem h20 : Covered xs20 := append (rs := B020.batch) (ss := xs21) B020.paid h21
noncomputable def xs19 := B019.batch ++ xs20
theorem h19 : Covered xs19 := append (rs := B019.batch) (ss := xs20) B019.paid h20
noncomputable def xs18 := B018.batch ++ xs19
theorem h18 : Covered xs18 := append (rs := B018.batch) (ss := xs19) B018.paid h19
noncomputable def xs17 := B017.batch ++ xs18
theorem h17 : Covered xs17 := append (rs := B017.batch) (ss := xs18) B017.paid h18
noncomputable def xs16 := B016.batch ++ xs17
theorem h16 : Covered xs16 := append (rs := B016.batch) (ss := xs17) B016.paid h17
noncomputable def xs15 := B015.batch ++ xs16
theorem h15 : Covered xs15 := append (rs := B015.batch) (ss := xs16) B015.paid h16
noncomputable def xs14 := B014.batch ++ xs15
theorem h14 : Covered xs14 := append (rs := B014.batch) (ss := xs15) B014.paid h15
noncomputable def xs13 := B013.batch ++ xs14
theorem h13 : Covered xs13 := append (rs := B013.batch) (ss := xs14) B013.paid h14
noncomputable def xs12 := B012.batch ++ xs13
theorem h12 : Covered xs12 := append (rs := B012.batch) (ss := xs13) B012.paid h13
noncomputable def xs11 := B011.batch ++ xs12
theorem h11 : Covered xs11 := append (rs := B011.batch) (ss := xs12) B011.paid h12
noncomputable def xs10 := B010.batch ++ xs11
theorem h10 : Covered xs10 := append (rs := B010.batch) (ss := xs11) B010.paid h11
noncomputable def xs9 := B009.batch ++ xs10
theorem h9 : Covered xs9 := append (rs := B009.batch) (ss := xs10) B009.paid h10
noncomputable def xs8 := B008.batch ++ xs9
theorem h8 : Covered xs8 := append (rs := B008.batch) (ss := xs9) B008.paid h9
noncomputable def xs7 := B007.batch ++ xs8
theorem h7 : Covered xs7 := append (rs := B007.batch) (ss := xs8) B007.paid h8
noncomputable def xs6 := B006.batch ++ xs7
theorem h6 : Covered xs6 := append (rs := B006.batch) (ss := xs7) B006.paid h7
noncomputable def xs5 := B005.batch ++ xs6
theorem h5 : Covered xs5 := append (rs := B005.batch) (ss := xs6) B005.paid h6
noncomputable def xs4 := B004.batch ++ xs5
theorem h4 : Covered xs4 := append (rs := B004.batch) (ss := xs5) B004.paid h5
noncomputable def xs3 := B003.batch ++ xs4
theorem h3 : Covered xs3 := append (rs := B003.batch) (ss := xs4) B003.paid h4
noncomputable def xs2 := B002.batch ++ xs3
theorem h2 : Covered xs2 := append (rs := B002.batch) (ss := xs3) B002.paid h3
noncomputable def xs1 := B001.batch ++ xs2
theorem h1 : Covered xs1 := append (rs := B001.batch) (ss := xs2) B001.paid h2
noncomputable def xs0 := B000.batch ++ xs1
theorem h0 : Covered xs0 := append (rs := B000.batch) (ss := xs1) B000.paid h1
end
end Thomson18.Leaf.Lite.Joined80
