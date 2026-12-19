import T18.WholeCombine
import T18.WholeParts.Part000
import T18.WholeParts.Part001
import T18.WholeParts.Part002
import T18.WholeParts.Part003
import T18.WholeParts.Part004
import T18.WholeParts.Part005
import T18.WholeParts.Part006
import T18.WholeParts.Part007
import T18.WholeParts.Part008
import T18.WholeParts.Part009
import T18.WholeParts.Part010
import T18.WholeParts.Part011
import T18.WholeParts.Part012
import T18.WholeParts.Part013
import T18.WholeParts.Part014
import T18.WholeParts.Part015
import T18.WholeParts.Part016
import T18.WholeParts.Part017
import T18.WholeParts.Part018
import T18.WholeParts.Part019
import T18.WholeParts.Part020
import T18.WholeParts.Part021
import T18.WholeParts.Part022
import T18.WholeParts.Part023
import T18.WholeParts.Part024
import T18.WholeParts.Part025
import T18.WholeParts.Part026
import T18.WholeParts.Part027
import T18.WholeParts.Part028
import T18.WholeParts.Part029
import T18.WholeParts.Part030
import T18.WholeParts.Part031
import T18.WholeParts.Part032
import T18.WholeParts.Part033
import T18.WholeParts.Part034
import T18.WholeParts.Part035
import T18.WholeParts.Part036
import T18.WholeParts.Part037
import T18.WholeParts.Part038
import T18.WholeParts.Part039
import T18.WholeParts.Part040
import T18.WholeParts.Part041
import T18.WholeParts.Part042
import T18.WholeParts.Part043
import T18.WholeParts.Part044
import T18.WholeParts.Part045
import T18.WholeParts.Part046
import T18.WholeParts.Part047
import T18.WholeParts.Part048
import T18.WholeParts.Part049
import T18.WholeParts.Part050
import T18.WholeParts.Part051
import T18.WholeParts.Part052
import T18.WholeParts.Part053
import T18.WholeParts.Part054
import T18.WholeParts.Part055
import T18.WholeParts.Part056
import T18.WholeParts.Part057
import T18.WholeParts.Part058
import T18.WholeParts.Part059
import T18.WholeParts.Part060
import T18.WholeParts.Part061
import T18.WholeParts.Part062
import T18.WholeParts.Part063
import T18.WholeParts.Part064
import T18.WholeParts.Part065
import T18.WholeParts.Part066
import T18.WholeParts.Part067
import T18.WholeParts.Part068
import T18.WholeParts.Part069
import T18.WholeParts.Part070
import T18.WholeParts.Part071
import T18.WholeParts.Part072
import T18.WholeParts.Part073
import T18.WholeParts.Part074
import T18.WholeParts.Part075
import T18.WholeParts.Part076
import T18.WholeParts.Part077
import T18.WholeParts.Part078
import T18.WholeParts.Part079
import T18.WholeParts.Part080
import T18.WholeParts.Part081
import T18.WholeParts.Part082
import T18.WholeParts.Part083
import T18.WholeParts.Part084
import T18.WholeParts.Part085
import T18.WholeParts.Part086
import T18.WholeParts.Part087
import T18.WholeParts.Part088

/-! The complete whole-box dispatch table. Discharging a priced or factored
key still requires a separate inequality, exactly as specified by Routes. -/
noncomputable section
namespace Thomson18.Whole
set_option maxRecDepth 8000
set_option maxHeartbeats 8000000

theorem checked0 : Summary blocks0 115 2297616712987452766859800084480 := ⟨valid0, size0, count0⟩

theorem checked1 : Summary blocks1 4265 13864928440475874442039523278895 := ⟨valid1, size1, count1⟩

def group0_2 := blocks0 ++ blocks1
theorem verifiedgroup0_2 : Summary group0_2 4380 16162545153463327208899323363375 := join checked0 checked1

theorem checked2 : Summary blocks2 44 188978561024 := ⟨valid2, size2, count2⟩

theorem checked3 : Summary blocks3 32768 22896938967802985320285384737743 := ⟨valid3, size3, count3⟩

theorem checked4 : Summary blocks4 32768 28522138506574007706875550761753 := ⟨valid4, size4, count4⟩

def group3_5 := blocks3 ++ blocks4
theorem verifiedgroup3_5 : Summary group3_5 65536 51419077474376993027160935499496 := join checked3 checked4

def group2_5 := blocks2 ++ group3_5
theorem verifiedgroup2_5 : Summary group2_5 65580 51419077474376993027349914060520 := join checked2 verifiedgroup3_5

def group0_5 := group0_2 ++ group2_5
theorem verifiedgroup0_5 : Summary group0_5 69960 67581622627840320236249237423895 := join verifiedgroup0_2 verifiedgroup2_5

theorem checked5 : Summary blocks5 5463 554597137784317826423301603528 := ⟨valid5, size5, count5⟩

theorem checked6 : Summary blocks6 3062 12390980649137 := ⟨valid6, size6, count6⟩

theorem checked7 : Summary blocks7 32768 5942112188772739636306651383713 := ⟨valid7, size7, count7⟩

def group6_8 := blocks6 ++ blocks7
theorem verifiedgroup6_8 : Summary group6_8 35830 5942112188772739648697632032850 := join checked6 checked7

def group5_8 := blocks5 ++ group6_8
theorem verifiedgroup5_8 : Summary group5_8 41293 6496709326557057475120933636378 := join checked5 verifiedgroup6_8

theorem checked8 : Summary blocks8 32768 9269695014630096231580236253193 := ⟨valid8, size8, count8⟩

theorem checked9 : Summary blocks9 32768 713053462739059633046215985528 := ⟨valid9, size9, count9⟩

theorem checked10 : Summary blocks10 32768 4516005263515981557453901793708 := ⟨valid10, size10, count10⟩

def group9_11 := blocks9 ++ blocks10
theorem verifiedgroup9_11 : Summary group9_11 65536 5229058726255041190500117779236 := join checked9 checked10

def group8_11 := blocks8 ++ group9_11
theorem verifiedgroup8_11 : Summary group8_11 98304 14498753740885137422080354032429 := join checked8 verifiedgroup9_11

def group5_11 := group5_8 ++ group8_11
theorem verifiedgroup5_11 : Summary group5_11 139597 20995463067442194897201287668807 := join verifiedgroup5_8 verifiedgroup8_11

def group0_11 := group0_5 ++ group5_11
theorem verifiedgroup0_11 : Summary group0_11 209557 88577085695282515133450525092702 := join verifiedgroup0_5 verifiedgroup5_11

theorem checked11 : Summary blocks11 32768 12834962327827331654505820326083 := ⟨valid11, size11, count11⟩

theorem checked12 : Summary blocks12 32768 1505335088010830220366660503243 := ⟨valid12, size12, count12⟩

def group11_13 := blocks11 ++ blocks12
theorem verifiedgroup11_13 : Summary group11_13 65536 14340297415838161874872480829326 := join checked11 checked12

theorem checked13 : Summary blocks13 32768 1901475900508364928363050043938 := ⟨valid13, size13, count13⟩

theorem checked14 : Summary blocks14 32768 13706472115853174251884111726203 := ⟨valid14, size14, count14⟩

theorem checked15 : Summary blocks15 32768 9745063989863256210499975513928 := ⟨valid15, size15, count15⟩

def group14_16 := blocks14 ++ blocks15
theorem verifiedgroup14_16 : Summary group14_16 65536 23451536105716430462384087240131 := join checked14 checked15

def group13_16 := blocks13 ++ group14_16
theorem verifiedgroup13_16 : Summary group13_16 98304 25353012006224795390747137284069 := join checked13 verifiedgroup14_16

def group11_16 := group11_13 ++ group13_16
theorem verifiedgroup11_16 : Summary group11_16 163840 39693309422062957265619618113395 := join verifiedgroup11_13 verifiedgroup13_16

theorem checked16 : Summary blocks16 32768 4595233426159373105706601285553 := ⟨valid16, size16, count16⟩

theorem checked17 : Summary blocks17 32768 4912146076179536964338470357748 := ⟨valid17, size17, count17⟩

theorem checked18 : Summary blocks18 32768 7922816251906049237564426028848 := ⟨valid18, size18, count18⟩

def group17_19 := blocks17 ++ blocks18
theorem verifiedgroup17_19 : Summary group17_19 65536 12834962328085586201902896386596 := join checked17 checked18

def group16_19 := blocks16 ++ group17_19
theorem verifiedgroup16_19 : Summary group16_19 98304 17430195754244959307609497672149 := join checked16 verifiedgroup17_19

theorem checked19 : Summary blocks19 32768 7685131764252575760058069026683 := ⟨valid19, size19, count19⟩

theorem checked20 : Summary blocks20 32768 1980704063188649962022979504803 := ⟨valid20, size20, count20⟩

theorem checked21 : Summary blocks21 984 3612067496079 := ⟨valid21, size21, count21⟩

def group20_22 := blocks20 ++ blocks21
theorem verifiedgroup20_22 : Summary group20_22 33752 1980704063188649965635047000882 := join checked20 checked21

def group19_22 := blocks19 ++ group20_22
theorem verifiedgroup19_22 : Summary group19_22 66520 9665835827441225725693116027565 := join checked19 verifiedgroup20_22

def group16_22 := group16_19 ++ group19_22
theorem verifiedgroup16_22 : Summary group16_22 164824 27096031581686185033302613699714 := join verifiedgroup16_19 verifiedgroup19_22

def group11_22 := group11_16 ++ group16_22
theorem verifiedgroup11_22 : Summary group11_22 328664 66789341003749142298922231813109 := join verifiedgroup11_16 verifiedgroup16_22

def group0_22 := group0_11 ++ group11_22
theorem verifiedgroup0_22 : Summary group0_22 538221 155366426699031657432372756905811 := join verifiedgroup0_11 verifiedgroup11_22

theorem checked22 : Summary blocks22 32768 128355097643843 := ⟨valid22, size22, count22⟩

theorem checked23 : Summary blocks23 15707 61241938675112 := ⟨valid23, size23, count23⟩

def group22_24 := blocks22 ++ blocks23
theorem verifiedgroup22_24 : Summary group22_24 48475 189597036318955 := join checked22 checked23

theorem checked24 : Summary blocks24 32768 2931442013156907825860800679138 := ⟨valid24, size24, count24⟩

theorem checked25 : Summary blocks25 32768 475368975233160107498175203918 := ⟨valid25, size25, count25⟩

theorem checked26 : Summary blocks26 32768 7764359926693053116542116432863 := ⟨valid26, size26, count26⟩

def group25_27 := blocks25 ++ blocks26
theorem verifiedgroup25_27 : Summary group25_27 65536 8239728901926213224040291636781 := join checked25 checked26

def group24_27 := blocks24 ++ group25_27
theorem verifiedgroup24_27 : Summary group24_27 98304 11171170915083121049901092315919 := join checked24 verifiedgroup25_27

def group22_27 := group22_24 ++ group24_27
theorem verifiedgroup22_27 : Summary group22_27 146779 11171170915083121239498128634874 := join verifiedgroup22_24 verifiedgroup24_27

theorem checked27 : Summary blocks27 32768 79228162532711210069595786038 := ⟨valid27, size27, count27⟩

theorem checked28 : Summary blocks28 32768 713053462646825909984723733488 := ⟨valid28, size28, count28⟩

theorem checked29 : Summary blocks29 32768 158456325065422290388229557358 := ⟨valid29, size29, count29⟩

def group28_30 := blocks28 ++ blocks29
theorem verifiedgroup28_30 : Summary group28_30 65536 871509787712248200372953290846 := join checked28 checked29

def group27_30 := blocks27 ++ group28_30
theorem verifiedgroup27_30 : Summary group27_30 98304 950737950244959410442549076884 := join checked27 verifiedgroup28_30

theorem checked30 : Summary blocks30 32768 950737950226512409319341821278 := ⟨valid30, size30, count30⟩

theorem checked31 : Summary blocks31 32768 18446865342111158708 := ⟨valid31, size31, count31⟩

theorem checked32 : Summary blocks32 32768 1743019575479836248013411454678 := ⟨valid32, size32, count32⟩

def group31_33 := blocks31 ++ blocks32
theorem verifiedgroup31_33 : Summary group31_33 65536 1743019575498283113355522613386 := join checked31 checked32

def group30_33 := blocks30 ++ group31_33
theorem verifiedgroup30_33 : Summary group30_33 98304 2693757525724795522674864434664 := join checked30 verifiedgroup31_33

def group27_33 := group27_30 ++ group30_33
theorem verifiedgroup27_33 : Summary group27_33 196608 3644495475969754933117413511548 := join verifiedgroup27_30 verifiedgroup30_33

def group22_33 := group22_27 ++ group27_33
theorem verifiedgroup22_33 : Summary group22_33 343387 14815666391052876172615542146422 := join verifiedgroup22_27 verifiedgroup27_33

theorem checked33 : Summary blocks33 32768 713053462702166143683321137813 := ⟨valid33, size33, count33⟩

theorem checked34 : Summary blocks34 32768 6021340351416131176845589613738 := ⟨valid34, size34, count34⟩

def group33_35 := blocks33 ++ blocks34
theorem verifiedgroup33_35 : Summary group33_35 65536 6734393814118297320528910751551 := join checked33 checked34

theorem checked35 : Summary blocks35 32768 3961408125860790961004223662768 := ⟨valid35, size35, count35⟩

theorem checked36 : Summary blocks36 32768 871509787804481795809492339193 := ⟨valid36, size36, count36⟩

theorem checked37 : Summary blocks37 32768 2535301200714713348049725295458 := ⟨valid37, size37, count37⟩

def group36_38 := blocks36 ++ blocks37
theorem verifiedgroup36_38 : Summary group36_38 65536 3406810988519195143859217634651 := join checked36 checked37

def group35_38 := blocks35 ++ group36_38
theorem verifiedgroup35_38 : Summary group35_38 98304 7368219114379986104863441297419 := join checked35 verifiedgroup36_38

def group33_38 := group33_35 ++ group35_38
theorem verifiedgroup33_38 : Summary group33_38 163840 14102612928498283425392352048970 := join verifiedgroup33_35 verifiedgroup35_38

theorem checked38 : Summary blocks38 32768 396140812608215303095846964348 := ⟨valid38, size38, count38⟩

theorem checked39 : Summary blocks39 32768 122990683492388 := ⟨valid39, size39, count39⟩

theorem checked40 : Summary blocks40 32768 6734393814155190680978362207073 := ⟨valid40, size40, count40⟩

def group39_41 := blocks39 ++ blocks40
theorem verifiedgroup39_41 : Summary group39_41 65536 6734393814155190803969045699461 := join checked39 checked40

def group38_41 := blocks38 ++ group39_41
theorem verifiedgroup38_41 : Summary group38_41 98304 7130534626763406107064892663809 := join checked38 verifiedgroup39_41

theorem checked41 : Summary blocks41 32768 3723723638465571898262057651453 := ⟨valid41, size41, count41⟩

theorem checked42 : Summary blocks42 32768 2614529363284317917434901171138 := ⟨valid42, size42, count42⟩

theorem checked43 : Summary blocks43 32768 7051306464230694775902988929773 := ⟨valid43, size43, count43⟩

def group42_44 := blocks42 ++ blocks43
theorem verifiedgroup42_44 : Summary group42_44 65536 9665835827515012693337890100911 := join checked42 checked43

def group41_44 := blocks41 ++ group42_44
theorem verifiedgroup41_44 : Summary group41_44 98304 13389559465980584591599947752364 := join checked41 verifiedgroup42_44

def group38_44 := group38_41 ++ group41_44
theorem verifiedgroup38_44 : Summary group38_44 196608 20520094092743990698664840416173 := join verifiedgroup38_41 verifiedgroup41_44

def group33_44 := group33_38 ++ group38_44
theorem verifiedgroup33_44 : Summary group33_44 360448 34622707021242274124057192465143 := join verifiedgroup33_38 verifiedgroup38_44

def group22_44 := group22_33 ++ group33_44
theorem verifiedgroup22_44 : Summary group22_44 703835 49438373412295150296672734611565 := join verifiedgroup22_33 verifiedgroup33_44

def group0_44 := group0_22 ++ group22_44
theorem verifiedgroup0_44 : Summary group0_44 1242056 204804800111326807729045491517376 := join verifiedgroup0_22 verifiedgroup22_44

theorem checked44 : Summary blocks44 32768 633825300224795295663125432648 := ⟨valid44, size44, count44⟩

theorem checked45 : Summary blocks45 32768 3169126500847274793284103310073 := ⟨valid45, size45, count45⟩

def group44_46 := blocks44 ++ blocks45
theorem verifiedgroup44_46 : Summary group44_46 65536 3802951801072070088947228742721 := join checked44 checked45

theorem checked46 : Summary blocks46 32768 2614529363099850473927551749713 := ⟨valid46, size46, count46⟩

theorem checked47 : Summary blocks47 32768 123811022245733 := ⟨valid47, size47, count47⟩

theorem checked48 : Summary blocks48 32768 2456073038071321795892900532458 := ⟨valid48, size48, count48⟩

def group47_49 := blocks47 ++ blocks48
theorem verifiedgroup47_49 : Summary group47_49 65536 2456073038071321919703922778191 := join checked47 checked48

def group46_49 := blocks46 ++ group47_49
theorem verifiedgroup46_49 : Summary group46_49 98304 5070602401171172393631474527904 := join checked46 verifiedgroup47_49

def group44_49 := group44_46 ++ group46_49
theorem verifiedgroup44_49 : Summary group44_49 163840 8873554202243242482578703270625 := join verifiedgroup44_46 verifiedgroup46_49

theorem checked49 : Summary blocks49 32768 3248354663416879360908342594803 := ⟨valid49, size49, count49⟩

theorem checked50 : Summary blocks50 32768 316912650075504223485882796703 := ⟨valid50, size50, count50⟩

theorem checked51 : Summary blocks51 32768 9903520314836444648582556945338 := ⟨valid51, size51, count51⟩

def group50_52 := blocks50 ++ blocks51
theorem verifiedgroup50_52 : Summary group50_52 65536 10220432964911948872068439742041 := join checked50 checked51

def group49_52 := blocks49 ++ group50_52
theorem verifiedgroup49_52 : Summary group49_52 98304 13468787628328828232976782336844 := join checked49 verifiedgroup50_52

theorem checked52 : Summary blocks52 32768 3961408125860790959939071773608 := ⟨valid52, size52, count52⟩

theorem checked53 : Summary blocks53 32768 5149830563703883235201466239228 := ⟨valid53, size53, count53⟩

theorem checked54 : Summary blocks54 32768 125546189032913 := ⟨valid54, size54, count54⟩

def group53_55 := blocks53 ++ blocks54
theorem verifiedgroup53_55 : Summary group53_55 65536 5149830563703883360747655272141 := join checked53 checked54

def group52_55 := blocks52 ++ group53_55
theorem verifiedgroup52_55 : Summary group52_55 98304 9111238689564674320686727045749 := join checked52 verifiedgroup53_55

def group49_55 := group49_52 ++ group52_55
theorem verifiedgroup49_55 : Summary group49_55 196608 22580026317893502553663509382593 := join verifiedgroup49_52 verifiedgroup52_55

def group44_55 := group44_49 ++ group49_55
theorem verifiedgroup44_55 : Summary group44_55 360448 31453580520136745036242212653218 := join verifiedgroup44_49 verifiedgroup49_55

theorem checked55 : Summary blocks55 32768 126495376805108 := ⟨valid55, size55, count55⟩

theorem checked56 : Summary blocks56 32768 79228162514264458183340724818 := ⟨valid56, size56, count56⟩

def group55_57 := blocks55 ++ blocks56
theorem verifiedgroup55_57 : Summary group55_57 65536 79228162514264584678717529926 := join checked55 checked56

theorem checked57 : Summary blocks57 754 2710124363899 := ⟨valid57, size57, count57⟩

theorem checked58 : Summary blocks58 32768 123720827932538 := ⟨valid58, size58, count58⟩

theorem checked59 : Summary blocks59 32768 122462402515103 := ⟨valid59, size59, count59⟩

def group58_60 := blocks58 ++ blocks59
theorem verifiedgroup58_60 : Summary group58_60 65536 246183230447641 := join checked58 checked59

def group57_60 := blocks57 ++ group58_60
theorem verifiedgroup57_60 : Summary group57_60 66290 248893354811540 := join checked57 verifiedgroup58_60

def group55_60 := group55_57 ++ group57_60
theorem verifiedgroup55_60 : Summary group55_60 131826 79228162514264833572072341466 := join verifiedgroup55_57 verifiedgroup57_60

theorem checked60 : Summary blocks60 32768 123390115450823 := ⟨valid60, size60, count60⟩

theorem checked61 : Summary blocks61 32768 124386547863263 := ⟨valid61, size61, count61⟩

theorem checked62 : Summary blocks62 32768 123531849371558 := ⟨valid62, size62, count62⟩

def group61_63 := blocks61 ++ blocks62
theorem verifiedgroup61_63 : Summary group61_63 65536 247918397234821 := join checked61 checked62

def group60_63 := blocks60 ++ group61_63
theorem verifiedgroup60_63 : Summary group60_63 98304 371308512685644 := join checked60 verifiedgroup61_63

theorem checked63 : Summary blocks63 2018 7967164334243 := ⟨valid63, size63, count63⟩

theorem checked64 : Summary blocks64 32768 2297616713061239866682192695088 := ⟨valid64, size64, count64⟩

theorem checked65 : Summary blocks65 32768 3169126500736594322060092641578 := ⟨valid65, size65, count65⟩

def group64_66 := blocks64 ++ blocks65
theorem verifiedgroup64_66 : Summary group64_66 65536 5466743213797834188742285336666 := join checked64 checked65

def group63_66 := blocks63 ++ group64_66
theorem verifiedgroup63_66 : Summary group63_66 67554 5466743213797834196709449670909 := join checked63 verifiedgroup64_66

def group60_66 := group60_63 ++ group63_66
theorem verifiedgroup60_66 : Summary group60_66 165858 5466743213797834568017962356553 := join verifiedgroup60_63 verifiedgroup63_66

def group55_66 := group55_60 ++ group60_66
theorem verifiedgroup55_66 : Summary group55_66 297684 5545971376312099401590034698019 := join verifiedgroup55_60 verifiedgroup60_66

def group44_66 := group44_55 ++ group55_66
theorem verifiedgroup44_66 : Summary group44_66 658132 36999551896448844437832247351237 := join verifiedgroup44_55 verifiedgroup55_66

theorem checked66 : Summary blocks66 32768 237684487579686625245879340778 := ⟨valid66, size66, count66⟩

theorem checked67 : Summary blocks67 32768 1188422437769305418286042714323 := ⟨valid67, size67, count67⟩

def group66_68 := blocks66 ++ blocks67
theorem verifiedgroup66_68 : Summary group66_68 65536 1426106925348992043531922055101 := join checked66 checked67

theorem checked68 : Summary blocks68 32768 158456325028528794123322266578 := ⟨valid68, size68, count68⟩

theorem checked69 : Summary blocks69 32768 713053462757506370355352047518 := ⟨valid69, size69, count69⟩

theorem checked70 : Summary blocks70 32768 3486039150756758183934662021498 := ⟨valid70, size70, count70⟩

def group69_71 := blocks69 ++ blocks70
theorem verifiedgroup69_71 : Summary group69_71 65536 4199092613514264554290014069016 := join checked69 checked70

def group68_71 := blocks68 ++ group69_71
theorem verifiedgroup68_71 : Summary group68_71 98304 4357548938542793348413336335594 := join checked68 verifiedgroup69_71

def group66_71 := group66_68 ++ group68_71
theorem verifiedgroup66_71 : Summary group66_71 163840 5783655863891785391945258390695 := join verifiedgroup66_68 verifiedgroup68_71

theorem checked71 : Summary blocks71 32768 554597137618297233410361396533 := ⟨valid71, size71, count71⟩

theorem checked72 : Summary blocks72 32768 1743019575479836246450043359298 := ⟨valid72, size72, count72⟩

theorem checked73 : Summary blocks73 32768 120482422592108 := ⟨valid73, size73, count73⟩

def group72_74 := blocks72 ++ blocks73
theorem verifiedgroup72_74 : Summary group72_74 65536 1743019575479836366932465951406 := join checked72 checked73

def group71_74 := blocks71 ++ group72_74
theorem verifiedgroup71_74 : Summary group71_74 98304 2297616713098133600342827347939 := join checked71 verifiedgroup72_74

theorem checked74 : Summary blocks74 32768 4912146076161090214372065677393 := ⟨valid74, size74, count74⟩

theorem checked75 : Summary blocks75 32768 2218388550583869016609002622913 := ⟨valid75, size75, count75⟩

theorem checked76 : Summary blocks76 32768 2772985688220612868980676234943 := ⟨valid76, size76, count76⟩

def group75_77 := blocks75 ++ blocks76
theorem verifiedgroup75_77 : Summary group75_77 65536 4991374238804481885589678857856 := join checked75 checked76

def group74_77 := blocks74 ++ group75_77
theorem verifiedgroup74_77 : Summary group74_77 98304 9903520314965572099961744535249 := join checked74 verifiedgroup75_77

def group71_77 := group71_74 ++ group74_77
theorem verifiedgroup71_77 : Summary group71_77 196608 12201137028063705700304571883188 := join verifiedgroup71_74 verifiedgroup74_77

def group66_77 := group66_71 ++ group71_77
theorem verifiedgroup66_77 : Summary group66_77 360448 17984792891955491092249830273883 := join verifiedgroup66_71 verifiedgroup71_77

theorem checked77 : Summary blocks77 32768 2772985688091485659240643694563 := ⟨valid77, size77, count77⟩

theorem checked78 : Summary blocks78 32768 554597137636743971733109740143 := ⟨valid78, size78, count78⟩

theorem checked79 : Summary blocks79 32768 2852213850661090225765371351773 := ⟨valid79, size79, count79⟩

def group78_80 := blocks78 ++ blocks79
theorem verifiedgroup78_80 : Summary group78_80 65536 3406810988297834197498481091916 := join checked78 checked79

def group77_80 := blocks77 ++ group78_80
theorem verifiedgroup77_80 : Summary group77_80 98304 6179796676389319856739124786479 := join checked77 verifiedgroup78_80

theorem checked80 : Summary blocks80 32768 4119864451018446839596267343693 := ⟨valid80, size80, count80⟩

theorem checked81 : Summary blocks81 32768 3089898338203883241870307889108 := ⟨valid81, size81, count81⟩

theorem checked82 : Summary blocks82 32768 4119864451000000095496787988308 := ⟨valid82, size82, count82⟩

def group81_83 := blocks81 ++ blocks82
theorem verifiedgroup81_83 : Summary group81_83 65536 7209762789203883337367095877416 := join checked81 checked82

def group80_83 := blocks80 ++ group81_83
theorem verifiedgroup80_83 : Summary group80_83 98304 11329627240222330176963363221109 := join checked80 verifiedgroup81_83

def group77_83 := group77_80 ++ group80_83
theorem verifiedgroup77_83 : Summary group77_83 196608 17509423916611650033702488007588 := join verifiedgroup77_80 verifiedgroup80_83

theorem checked83 : Summary blocks83 32768 18446865913341808943 := ⟨valid83, size83, count83⟩

theorem checked84 : Summary blocks84 19480 69840463203475 := ⟨valid84, size84, count84⟩

theorem checked85 : Summary blocks85 32768 118279104369773 := ⟨valid85, size85, count85⟩

def group84_86 := blocks84 ++ blocks85
theorem verifiedgroup84_86 : Summary group84_86 52248 188119567573248 := join checked84 checked85

def group83_86 := blocks83 ++ group84_86
theorem verifiedgroup83_86 : Summary group83_86 85016 18447054032909382191 := join checked83 verifiedgroup84_86

theorem checked86 : Summary blocks86 32768 119185342469018 := ⟨valid86, size86, count86⟩

theorem checked87 : Summary blocks87 32768 118678536328208 := ⟨valid87, size87, count87⟩

theorem checked88 : Summary blocks88 4975 18700287607405 := ⟨valid88, size88, count88⟩

def group87_89 := blocks87 ++ blocks88
theorem verifiedgroup87_89 : Summary group87_89 37743 137378823935613 := join checked87 checked88

def group86_89 := blocks86 ++ group87_89
theorem verifiedgroup86_89 : Summary group86_89 70511 256564166404631 := join checked86 verifiedgroup87_89

def group83_89 := group83_86 ++ group86_89
theorem verifiedgroup83_89 : Summary group83_89 155527 18447310597075786822 := join verifiedgroup83_86 verifiedgroup86_89

def group77_89 := group77_83 ++ group83_89
theorem verifiedgroup77_89 : Summary group77_89 352135 17509423916630097344299563794410 := join verifiedgroup77_83 verifiedgroup83_89

def group66_89 := group66_77 ++ group77_89
theorem verifiedgroup66_89 : Summary group66_89 712583 35494216808585588436549394068293 := join verifiedgroup66_77 verifiedgroup77_89

def group44_89 := group44_66 ++ group66_89
theorem verifiedgroup44_89 : Summary group44_89 1370715 72493768705034432874381641419530 := join verifiedgroup44_66 verifiedgroup66_89

def group0_89 := group0_44 ++ group44_89
theorem verifiedgroup0_89 : Summary group0_89 2612771 277298568816361240603427132936906 := join verifiedgroup0_44 verifiedgroup44_89

def census := group0_89
theorem dispatch : Summary census 2612771 (266954 + 2341426*2^32 + 891*2^64 + 3500*2^96) :=
  verifiedgroup0_89

#print axioms dispatch
end Thomson18.Whole
