import T18.PriceLaneBridge
import T18.PriceBatchSound
import T18.PriceBridge
import T18.WholeArchive
import T18.PriceDispatch.Part000
import T18.PriceDispatch.Part001
import T18.PriceDispatch.Part002
import T18.PriceDispatch.Part003
import T18.PriceDispatch.Part004
import T18.PriceDispatch.Part005
import T18.PriceDispatch.Part006
import T18.PriceDispatch.Part007
import T18.PriceDispatch.Part008
import T18.PriceDispatch.Part009
import T18.PriceDispatch.Part010
import T18.PriceDispatch.Part011
import T18.PriceDispatch.Part012
import T18.PriceDispatch.Part013
import T18.PriceDispatch.Part014
import T18.PriceDispatch.Part015
import T18.PriceDispatch.Part016
import T18.PriceDispatch.Part017
import T18.PriceDispatch.Part018
import T18.PriceDispatch.Part019
import T18.PriceDispatch.Part020
import T18.PriceDispatch.Part021
import T18.PriceDispatch.Part022
import T18.PriceDispatch.Part023
import T18.PriceDispatch.Part024
import T18.PriceDispatch.Part025
import T18.PriceDispatch.Part026
import T18.PriceDispatch.Part027
import T18.PriceDispatch.Part028
import T18.PriceDispatch.Part029
import T18.PriceDispatch.Part030
import T18.PriceDispatch.Part031
import T18.PriceDispatch.Part032
import T18.PriceDispatch.Part033
import T18.PriceDispatch.Part034
import T18.PriceDispatch.Part035
import T18.PriceDispatch.Part036
import T18.PriceDispatch.Part037
import T18.PriceDispatch.Part038
import T18.PriceDispatch.Part039
import T18.PriceDispatch.Part040
import T18.PriceDispatch.Part041
import T18.PriceDispatch.Part042
import T18.PriceDispatch.Part043
import T18.PriceDispatch.Part044
import T18.PriceDispatch.Part045
import T18.PriceDispatch.Part046
import T18.PriceDispatch.Part047
import T18.PriceDispatch.Part048
import T18.PriceDispatch.Part049
import T18.PriceDispatch.Part050
import T18.PriceDispatch.Part051
import T18.PriceDispatch.Part052
import T18.PriceDispatch.Part053
import T18.PriceDispatch.Part054
import T18.PriceDispatch.Part055
import T18.PriceDispatch.Part056
import T18.PriceDispatch.Part057
import T18.PriceDispatch.Part058
import T18.PriceDispatch.Part059
import T18.PriceDispatch.Part060
import T18.PriceDispatch.Part061
import T18.PriceDispatch.Part062
import T18.PriceDispatch.Part063
import T18.PriceDispatch.Part064
import T18.PriceDispatch.Part065
import T18.PriceDispatch.Part066
import T18.PriceDispatch.Part067
import T18.PriceDispatch.Part068
import T18.PriceDispatch.Part069
import T18.PriceDispatch.Part070
import T18.PriceDispatch.Part071
import T18.PriceDispatch.Part072
import T18.PriceDispatch.Part073
import T18.PriceDispatch.Part074
import T18.PriceDispatch.Part075
import T18.PriceDispatch.Part076
import T18.PriceDispatch.Part077
import T18.PriceDispatch.Part078
import T18.PriceDispatch.Part079
import T18.PriceDispatch.Part080
import T18.PriceDispatch.Part081
import T18.PriceDispatch.Part082
import T18.PriceDispatch.Part083
import T18.PriceDispatch.Part084
import T18.PriceDispatch.Part085
import T18.PriceDispatch.Part086
import T18.PriceDispatch.Part087
import T18.PriceDispatch.Part088

/-! Price audit on the original block lists, with no duplicate graph literals. -/
noncomputable section
namespace Thomson18.PriceCore
open Whole
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000
set_option Elab.async false

theorem audit_append {a b : List Block} (ha : Cover.PriceAudit a) (hb : Cover.PriceAudit b) :
    Cover.PriceAudit (a ++ b) :=
  fun d hd => (List.mem_append.mp hd).elim (ha d) (hb d)
theorem price0_2 : Cover.PriceAudit group0_2 := audit_append (sound P000.all) (sound P001.all)
theorem price3_5 : Cover.PriceAudit group3_5 := audit_append (sound P003.all) (sound P004.all)
theorem price2_5 : Cover.PriceAudit group2_5 := audit_append (sound P002.all) price3_5
theorem price0_5 : Cover.PriceAudit group0_5 := audit_append price0_2 price2_5
theorem price6_8 : Cover.PriceAudit group6_8 := audit_append (sound P006.all) (PriceLanes.sound PriceLanes.P007.all)
theorem price5_8 : Cover.PriceAudit group5_8 := audit_append (sound P005.all) price6_8
theorem price9_11 : Cover.PriceAudit group9_11 := audit_append (PriceLanes.sound PriceLanes.P009.all) (PriceLanes.sound PriceLanes.P010.all)
theorem price8_11 : Cover.PriceAudit group8_11 := audit_append (PriceLanes.sound PriceLanes.P008.all) price9_11
theorem price5_11 : Cover.PriceAudit group5_11 := audit_append price5_8 price8_11
theorem price0_11 : Cover.PriceAudit group0_11 := audit_append price0_5 price5_11
theorem price11_13 : Cover.PriceAudit group11_13 := audit_append (PriceLanes.sound PriceLanes.P011.all) (PriceLanes.sound PriceLanes.P012.all)
theorem price14_16 : Cover.PriceAudit group14_16 := audit_append (PriceLanes.sound PriceLanes.P014.all) (PriceLanes.sound PriceLanes.P015.all)
theorem price13_16 : Cover.PriceAudit group13_16 := audit_append (PriceLanes.sound PriceLanes.P013.all) price14_16
theorem price11_16 : Cover.PriceAudit group11_16 := audit_append price11_13 price13_16
theorem price17_19 : Cover.PriceAudit group17_19 := audit_append (PriceLanes.sound PriceLanes.P017.all) (PriceLanes.sound PriceLanes.P018.all)
theorem price16_19 : Cover.PriceAudit group16_19 := audit_append (PriceLanes.sound PriceLanes.P016.all) price17_19
theorem price20_22 : Cover.PriceAudit group20_22 := audit_append (PriceLanes.sound PriceLanes.P020.all) (PriceLanes.sound PriceLanes.P021.all)
theorem price19_22 : Cover.PriceAudit group19_22 := audit_append (PriceLanes.sound PriceLanes.P019.all) price20_22
theorem price16_22 : Cover.PriceAudit group16_22 := audit_append price16_19 price19_22
theorem price11_22 : Cover.PriceAudit group11_22 := audit_append price11_16 price16_22
theorem price0_22 : Cover.PriceAudit group0_22 := audit_append price0_11 price11_22
theorem price22_24 : Cover.PriceAudit group22_24 := audit_append (PriceLanes.sound PriceLanes.P022.all) (PriceLanes.sound PriceLanes.P023.all)
theorem price25_27 : Cover.PriceAudit group25_27 := audit_append (PriceLanes.sound PriceLanes.P025.all) (PriceLanes.sound PriceLanes.P026.all)
theorem price24_27 : Cover.PriceAudit group24_27 := audit_append (PriceLanes.sound PriceLanes.P024.all) price25_27
theorem price22_27 : Cover.PriceAudit group22_27 := audit_append price22_24 price24_27
theorem price28_30 : Cover.PriceAudit group28_30 := audit_append (PriceLanes.sound PriceLanes.P028.all) (PriceLanes.sound PriceLanes.P029.all)
theorem price27_30 : Cover.PriceAudit group27_30 := audit_append (PriceLanes.sound PriceLanes.P027.all) price28_30
theorem price31_33 : Cover.PriceAudit group31_33 := audit_append (PriceLanes.sound PriceLanes.P031.all) (PriceLanes.sound PriceLanes.P032.all)
theorem price30_33 : Cover.PriceAudit group30_33 := audit_append (PriceLanes.sound PriceLanes.P030.all) price31_33
theorem price27_33 : Cover.PriceAudit group27_33 := audit_append price27_30 price30_33
theorem price22_33 : Cover.PriceAudit group22_33 := audit_append price22_27 price27_33
theorem price33_35 : Cover.PriceAudit group33_35 := audit_append (PriceLanes.sound PriceLanes.P033.all) (PriceLanes.sound PriceLanes.P034.all)
theorem price36_38 : Cover.PriceAudit group36_38 := audit_append (PriceLanes.sound PriceLanes.P036.all) (PriceLanes.sound PriceLanes.P037.all)
theorem price35_38 : Cover.PriceAudit group35_38 := audit_append (PriceLanes.sound PriceLanes.P035.all) price36_38
theorem price33_38 : Cover.PriceAudit group33_38 := audit_append price33_35 price35_38
theorem price39_41 : Cover.PriceAudit group39_41 := audit_append (PriceLanes.sound PriceLanes.P039.all) (PriceLanes.sound PriceLanes.P040.all)
theorem price38_41 : Cover.PriceAudit group38_41 := audit_append (PriceLanes.sound PriceLanes.P038.all) price39_41
theorem price42_44 : Cover.PriceAudit group42_44 := audit_append (PriceLanes.sound PriceLanes.P042.all) (PriceLanes.sound PriceLanes.P043.all)
theorem price41_44 : Cover.PriceAudit group41_44 := audit_append (PriceLanes.sound PriceLanes.P041.all) price42_44
theorem price38_44 : Cover.PriceAudit group38_44 := audit_append price38_41 price41_44
theorem price33_44 : Cover.PriceAudit group33_44 := audit_append price33_38 price38_44
theorem price22_44 : Cover.PriceAudit group22_44 := audit_append price22_33 price33_44
theorem price0_44 : Cover.PriceAudit group0_44 := audit_append price0_22 price22_44
theorem price44_46 : Cover.PriceAudit group44_46 := audit_append (PriceLanes.sound PriceLanes.P044.all) (PriceLanes.sound PriceLanes.P045.all)
theorem price47_49 : Cover.PriceAudit group47_49 := audit_append (PriceLanes.sound PriceLanes.P047.all) (PriceLanes.sound PriceLanes.P048.all)
theorem price46_49 : Cover.PriceAudit group46_49 := audit_append (PriceLanes.sound PriceLanes.P046.all) price47_49
theorem price44_49 : Cover.PriceAudit group44_49 := audit_append price44_46 price46_49
theorem price50_52 : Cover.PriceAudit group50_52 := audit_append (PriceLanes.sound PriceLanes.P050.all) (PriceLanes.sound PriceLanes.P051.all)
theorem price49_52 : Cover.PriceAudit group49_52 := audit_append (PriceLanes.sound PriceLanes.P049.all) price50_52
theorem price53_55 : Cover.PriceAudit group53_55 := audit_append (PriceLanes.sound PriceLanes.P053.all) (PriceLanes.sound PriceLanes.P054.all)
theorem price52_55 : Cover.PriceAudit group52_55 := audit_append (PriceLanes.sound PriceLanes.P052.all) price53_55
theorem price49_55 : Cover.PriceAudit group49_55 := audit_append price49_52 price52_55
theorem price44_55 : Cover.PriceAudit group44_55 := audit_append price44_49 price49_55
theorem price55_57 : Cover.PriceAudit group55_57 := audit_append (PriceLanes.sound PriceLanes.P055.all) (PriceLanes.sound PriceLanes.P056.all)
theorem price58_60 : Cover.PriceAudit group58_60 := audit_append (PriceLanes.sound PriceLanes.P058.all) (PriceLanes.sound PriceLanes.P059.all)
theorem price57_60 : Cover.PriceAudit group57_60 := audit_append (PriceLanes.sound PriceLanes.P057.all) price58_60
theorem price55_60 : Cover.PriceAudit group55_60 := audit_append price55_57 price57_60
theorem price61_63 : Cover.PriceAudit group61_63 := audit_append (PriceLanes.sound PriceLanes.P061.all) (PriceLanes.sound PriceLanes.P062.all)
theorem price60_63 : Cover.PriceAudit group60_63 := audit_append (PriceLanes.sound PriceLanes.P060.all) price61_63
theorem price64_66 : Cover.PriceAudit group64_66 := audit_append (PriceLanes.sound PriceLanes.P064.all) (PriceLanes.sound PriceLanes.P065.all)
theorem price63_66 : Cover.PriceAudit group63_66 := audit_append (PriceLanes.sound PriceLanes.P063.all) price64_66
theorem price60_66 : Cover.PriceAudit group60_66 := audit_append price60_63 price63_66
theorem price55_66 : Cover.PriceAudit group55_66 := audit_append price55_60 price60_66
theorem price44_66 : Cover.PriceAudit group44_66 := audit_append price44_55 price55_66
theorem price66_68 : Cover.PriceAudit group66_68 := audit_append (PriceBatch.sound PriceBatch.P066.all) (PriceBatch.sound PriceBatch.P067.all)
theorem price69_71 : Cover.PriceAudit group69_71 := audit_append (PriceBatch.sound PriceBatch.P069.all) (PriceBatch.sound PriceBatch.P070.all)
theorem price68_71 : Cover.PriceAudit group68_71 := audit_append (PriceBatch.sound PriceBatch.P068.all) price69_71
theorem price66_71 : Cover.PriceAudit group66_71 := audit_append price66_68 price68_71
theorem price72_74 : Cover.PriceAudit group72_74 := audit_append (PriceBatch.sound PriceBatch.P072.all) (PriceBatch.sound PriceBatch.P073.all)
theorem price71_74 : Cover.PriceAudit group71_74 := audit_append (PriceBatch.sound PriceBatch.P071.all) price72_74
theorem price75_77 : Cover.PriceAudit group75_77 := audit_append (PriceBatch.sound PriceBatch.P075.all) (PriceBatch.sound PriceBatch.P076.all)
theorem price74_77 : Cover.PriceAudit group74_77 := audit_append (PriceBatch.sound PriceBatch.P074.all) price75_77
theorem price71_77 : Cover.PriceAudit group71_77 := audit_append price71_74 price74_77
theorem price66_77 : Cover.PriceAudit group66_77 := audit_append price66_71 price71_77
theorem price78_80 : Cover.PriceAudit group78_80 := audit_append (PriceBatch.sound PriceBatch.P078.all) (PriceBatch.sound PriceBatch.P079.all)
theorem price77_80 : Cover.PriceAudit group77_80 := audit_append (PriceBatch.sound PriceBatch.P077.all) price78_80
theorem price81_83 : Cover.PriceAudit group81_83 := audit_append (PriceBatch.sound PriceBatch.P081.all) (PriceBatch.sound PriceBatch.P082.all)
theorem price80_83 : Cover.PriceAudit group80_83 := audit_append (PriceBatch.sound PriceBatch.P080.all) price81_83
theorem price77_83 : Cover.PriceAudit group77_83 := audit_append price77_80 price80_83
theorem price84_86 : Cover.PriceAudit group84_86 := audit_append (PriceBatch.sound PriceBatch.P084.all) (PriceBatch.sound PriceBatch.P085.all)
theorem price83_86 : Cover.PriceAudit group83_86 := audit_append (PriceBatch.sound PriceBatch.P083.all) price84_86
theorem price87_89 : Cover.PriceAudit group87_89 := audit_append (PriceBatch.sound PriceBatch.P087.all) (PriceBatch.sound PriceBatch.P088.all)
theorem price86_89 : Cover.PriceAudit group86_89 := audit_append (PriceBatch.sound PriceBatch.P086.all) price87_89
theorem price83_89 : Cover.PriceAudit group83_89 := audit_append price83_86 price86_89
theorem price77_89 : Cover.PriceAudit group77_89 := audit_append price77_83 price83_89
theorem price66_89 : Cover.PriceAudit group66_89 := audit_append price66_77 price77_89
theorem price44_89 : Cover.PriceAudit group44_89 := audit_append price44_66 price66_89
theorem price0_89 : Cover.PriceAudit group0_89 := audit_append price0_44 price44_89


theorem complete : Cover.PriceAudit census := price0_89

#print axioms complete
end Thomson18.PriceCore
