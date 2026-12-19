import T18.OrderedBatchBridge
import T18.OrderedSmall08Batch03
import T18.OrderedBroad
import T18.OrderedCentralCatalog
import T18.OrderedEastCatalog
import T18.OrderedNorthCatalog
import T18.OrderedPrimeCatalog
import T18.OrderedSmall02
import T18.OrderedSmall04
import T18.OrderedSmall05
import T18.OrderedSmall06
import T18.OrderedSmall07
import T18.OrderedUpperCatalog

namespace Thomson18.Ordered.ExactSmall08
noncomputable section
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 30000

theorem code0 : Leaf.catalogCheck speed0 (Dynamic.columns col0) = true := by decide +kernel
theorem ok0 : Leaf.ValidTable speed0 (Dynamic.line 715541752 827755491) (Leaf.readCols (Dynamic.columns col0)) :=
  Dynamic.table code0 rows0

theorem code1 : Leaf.catalogCheck speed1 (Dynamic.columns col1) = true := by decide +kernel
theorem ok1 : Leaf.ValidTable speed1 (Dynamic.line 715541752 853919875) (Leaf.readCols (Dynamic.columns col1)) :=
  Dynamic.table code1 rows1

theorem code22 : Leaf.catalogCheck speed22 (Dynamic.columns col22) = true := by decide +kernel
theorem ok22 : Leaf.ValidTable speed22 (Dynamic.line 715541752 1043889680) (Leaf.readCols (Dynamic.columns col22)) :=
  Dynamic.table code22 rows22

theorem code39 : Leaf.catalogCheck speed39 (Dynamic.columns col39) = true := by decide +kernel
theorem ok39 : Leaf.ValidTable speed39 (Dynamic.line 1016713167 1043889680) (Leaf.readCols (Dynamic.columns col39)) :=
  Dynamic.table code39 rows39

theorem code40 : Leaf.catalogCheck speed40 (Dynamic.columns col40) = true := by decide +kernel
theorem ok40 : Leaf.ValidTable speed40 (Dynamic.line 1035882357 1122497217) (Leaf.readCols (Dynamic.columns col40)) :=
  Dynamic.table code40 rows40

theorem code41 : Leaf.catalogCheck speed41 (Dynamic.columns col41) = true := by decide +kernel
theorem ok41 : Leaf.ValidTable speed41 (Dynamic.line 1062876128 1066632863) (Leaf.readCols (Dynamic.columns col41)) :=
  Dynamic.table code41 rows41

theorem code58 : Leaf.catalogCheck speed58 (Dynamic.columns col58) = true := by decide +kernel
theorem ok58 : Leaf.ValidTable speed58 (Dynamic.line 1140175425 1561787167) (Leaf.readCols (Dynamic.columns col58)) :=
  Dynamic.table code58 rows58

theorem code71 : Leaf.catalogCheck speed71 (Dynamic.columns col71) = true := by decide +kernel
theorem ok71 : Leaf.ValidTable speed71 (Dynamic.line 1222564494 1262800042) (Leaf.readCols (Dynamic.columns col71)) :=
  Dynamic.table code71 rows71

theorem code73 : Leaf.catalogCheck speed73 (Dynamic.columns col73) = true := by decide +kernel
theorem ok73 : Leaf.ValidTable speed73 (Dynamic.line 1224744871 1344180363) (Leaf.readCols (Dynamic.columns col73)) :=
  Dynamic.table code73 rows73

theorem code74 : Leaf.catalogCheck speed74 (Dynamic.columns col74) = true := by decide +kernel
theorem ok74 : Leaf.ValidTable speed74 (Dynamic.line 1224744871 1465706088) (Leaf.readCols (Dynamic.columns col74)) :=
  Dynamic.table code74 rows74

theorem code80 : Leaf.catalogCheck speed80 (Dynamic.columns col80) = true := by decide +kernel
theorem ok80 : Leaf.ValidTable speed80 (Dynamic.line 1241799458 1718739624) (Leaf.readCols (Dynamic.columns col80)) :=
  Dynamic.table code80 rows80

theorem code81 : Leaf.catalogCheck speed81 (Dynamic.columns col81) = true := by decide +kernel
theorem ok81 : Leaf.ValidTable speed81 (Dynamic.line 1254058987 1262800042) (Leaf.readCols (Dynamic.columns col81)) :=
  Dynamic.table code81 rows81

theorem code82 : Leaf.catalogCheck speed82 (Dynamic.columns col82) = true := by decide +kernel
theorem ok82 : Leaf.ValidTable speed82 (Dynamic.line 1254058987 1695483396) (Leaf.readCols (Dynamic.columns col82)) :=
  Dynamic.table code82 rows82

theorem code85 : Leaf.catalogCheck speed85 (Dynamic.columns col85) = true := by decide +kernel
theorem ok85 : Leaf.ValidTable speed85 (Dynamic.line 1269181172 1314085556) (Leaf.readCols (Dynamic.columns col85)) :=
  Dynamic.table code85 rows85

theorem code86 : Leaf.catalogCheck speed86 (Dynamic.columns col86) = true := by decide +kernel
theorem ok86 : Leaf.ValidTable speed86 (Dynamic.line 1269181172 1734018699) (Leaf.readCols (Dynamic.columns col86)) :=
  Dynamic.table code86 rows86

theorem code94 : Leaf.catalogCheck speed94 (Dynamic.columns col94) = true := by decide +kernel
theorem ok94 : Leaf.ValidTable speed94 (Dynamic.line 1294088074 1767106094) (Leaf.readCols (Dynamic.columns col94)) :=
  Dynamic.table code94 rows94

theorem code100 : Leaf.catalogCheck speed100 (Dynamic.columns col100) = true := by decide +kernel
theorem ok100 : Leaf.ValidTable speed100 (Dynamic.line 1322409537 1395982445) (Leaf.readCols (Dynamic.columns col100)) :=
  Dynamic.table code100 rows100

theorem code102 : Leaf.catalogCheck speed102 (Dynamic.columns col102) = true := by decide +kernel
theorem ok102 : Leaf.ValidTable speed102 (Dynamic.line 1338942487 1408107590) (Leaf.readCols (Dynamic.columns col102)) :=
  Dynamic.table code102 rows102

theorem code103 : Leaf.catalogCheck speed103 (Dynamic.columns col103) = true := by decide +kernel
theorem ok103 : Leaf.ValidTable speed103 (Dynamic.line 1338942487 1829417116) (Leaf.readCols (Dynamic.columns col103)) :=
  Dynamic.table code103 rows103

theorem code109 : Leaf.catalogCheck speed109 (Dynamic.columns col109) = true := by decide +kernel
theorem ok109 : Leaf.ValidTable speed109 (Dynamic.line 1359541320 1363947434) (Leaf.readCols (Dynamic.columns col109)) :=
  Dynamic.table code109 rows109

theorem code110 : Leaf.catalogCheck speed110 (Dynamic.columns col110) = true := by decide +kernel
theorem ok110 : Leaf.ValidTable speed110 (Dynamic.line 1359693709 1424347916) (Leaf.readCols (Dynamic.columns col110)) :=
  Dynamic.table code110 rows110

theorem code111 : Leaf.catalogCheck speed111 (Dynamic.columns col111) = true := by decide +kernel
theorem ok111 : Leaf.ValidTable speed111 (Dynamic.line 1359693709 1829417116) (Leaf.readCols (Dynamic.columns col111)) :=
  Dynamic.table code111 rows111

theorem code115 : Leaf.catalogCheck speed115 (Dynamic.columns col115) = true := by decide +kernel
theorem ok115 : Leaf.ValidTable speed115 (Dynamic.line 1408107589 1430652643) (Leaf.readCols (Dynamic.columns col115)) :=
  Dynamic.table code115 rows115

theorem code124 : Leaf.catalogCheck speed124 (Dynamic.columns col124) = true := by decide +kernel
theorem ok124 : Leaf.ValidTable speed124 (Dynamic.line 1514324652 1561787167) (Leaf.readCols (Dynamic.columns col124)) :=
  Dynamic.table code124 rows124

theorem code125 : Leaf.catalogCheck speed125 (Dynamic.columns col125) = true := by decide +kernel
theorem ok125 : Leaf.ValidTable speed125 (Dynamic.line 1529802057 1594457380) (Leaf.readCols (Dynamic.columns col125)) :=
  Dynamic.table code125 rows125

theorem code127 : Leaf.catalogCheck speed127 (Dynamic.columns col127) = true := by decide +kernel
theorem ok127 : Leaf.ValidTable speed127 (Dynamic.line 1536229149 1584390841) (Leaf.readCols (Dynamic.columns col127)) :=
  Dynamic.table code127 rows127

theorem code130 : Leaf.catalogCheck speed130 (Dynamic.columns col130) = true := by decide +kernel
theorem ok130 : Leaf.ValidTable speed130 (Dynamic.line 1536229149 1684770295) (Leaf.readCols (Dynamic.columns col130)) :=
  Dynamic.table code130 rows130

theorem code136 : Leaf.catalogCheck speed136 (Dynamic.columns col136) = true := by decide +kernel
theorem ok136 : Leaf.ValidTable speed136 (Dynamic.line 1536229149 1910174596) (Leaf.readCols (Dynamic.columns col136)) :=
  Dynamic.table code136 rows136

theorem code141 : Leaf.catalogCheck speed141 (Dynamic.columns col141) = true := by decide +kernel
theorem ok141 : Leaf.ValidTable speed141 (Dynamic.line 1599139893 1617791210) (Leaf.readCols (Dynamic.columns col141)) :=
  Dynamic.table code141 rows141

theorem code146 : Leaf.catalogCheck speed146 (Dynamic.columns col146) = true := by decide +kernel
theorem ok146 : Leaf.ValidTable speed146 (Dynamic.line 1666344863 1836305626) (Leaf.readCols (Dynamic.columns col146)) :=
  Dynamic.table code146 rows146

theorem code147 : Leaf.catalogCheck speed147 (Dynamic.columns col147) = true := by decide +kernel
theorem ok147 : Leaf.ValidTable speed147 (Dynamic.line 1676075446 1985252857) (Leaf.readCols (Dynamic.columns col147)) :=
  Dynamic.table code147 rows147

theorem code149 : Leaf.catalogCheck speed149 (Dynamic.columns col149) = true := by decide +kernel
theorem ok149 : Leaf.ValidTable speed149 (Dynamic.line 1685842784 1718739624) (Leaf.readCols (Dynamic.columns col149)) :=
  Dynamic.table code149 rows149

theorem code150 : Leaf.catalogCheck speed150 (Dynamic.columns col150) = true := by decide +kernel
theorem ok150 : Leaf.ValidTable speed150 (Dynamic.line 1695483395 1836305626) (Leaf.readCols (Dynamic.columns col150)) :=
  Dynamic.table code150 rows150

theorem code151 : Leaf.catalogCheck speed151 (Dynamic.columns col151) = true := by decide +kernel
theorem ok151 : Leaf.ValidTable speed151 (Dynamic.line 1707238689 1731665079) (Leaf.readCols (Dynamic.columns col151)) :=
  Dynamic.table code151 rows151

theorem code153 : Leaf.catalogCheck speed153 (Dynamic.columns col153) = true := by decide +kernel
theorem ok153 : Leaf.ValidTable speed153 (Dynamic.line 1727202623 1754203211) (Leaf.readCols (Dynamic.columns col153)) :=
  Dynamic.table code153 rows153

theorem code155 : Leaf.catalogCheck speed155 (Dynamic.columns col155) = true := by decide +kernel
theorem ok155 : Leaf.ValidTable speed155 (Dynamic.line 1728775272 1836305626) (Leaf.readCols (Dynamic.columns col155)) :=
  Dynamic.table code155 rows155

theorem code156 : Leaf.catalogCheck speed156 (Dynamic.columns col156) = true := by decide +kernel
theorem ok156 : Leaf.ValidTable speed156 (Dynamic.line 1730672962 1743911955) (Leaf.readCols (Dynamic.columns col156)) :=
  Dynamic.table code156 rows156

theorem code158 : Leaf.catalogCheck speed158 (Dynamic.columns col158) = true := by decide +kernel
theorem ok158 : Leaf.ValidTable speed158 (Dynamic.line 1734018698 1858063509) (Leaf.readCols (Dynamic.columns col158)) :=
  Dynamic.table code158 rows158

theorem code160 : Leaf.catalogCheck speed160 (Dynamic.columns col160) = true := by decide +kernel
theorem ok160 : Leaf.ValidTable speed160 (Dynamic.line 1740305704 1793506048) (Leaf.readCols (Dynamic.columns col160)) :=
  Dynamic.table code160 rows160

theorem code162 : Leaf.catalogCheck speed162 (Dynamic.columns col162) = true := by decide +kernel
theorem ok162 : Leaf.ValidTable speed162 (Dynamic.line 1747349107 1985252857) (Leaf.readCols (Dynamic.columns col162)) :=
  Dynamic.table code162 rows162

theorem code163 : Leaf.catalogCheck speed163 (Dynamic.columns col163) = true := by decide +kernel
theorem ok163 : Leaf.ValidTable speed163 (Dynamic.line 1747349107 2000000001) (Leaf.readCols (Dynamic.columns col163)) :=
  Dynamic.table code163 rows163

theorem code164 : Leaf.catalogCheck speed164 (Dynamic.columns col164) = true := by decide +kernel
theorem ok164 : Leaf.ValidTable speed164 (Dynamic.line 1753050317 1789744512) (Leaf.readCols (Dynamic.columns col164)) :=
  Dynamic.table code164 rows164

theorem code165 : Leaf.catalogCheck speed165 (Dynamic.columns col165) = true := by decide +kernel
theorem ok165 : Leaf.ValidTable speed165 (Dynamic.line 1753050317 1994789567) (Leaf.readCols (Dynamic.columns col165)) :=
  Dynamic.table code165 rows165

theorem code166 : Leaf.catalogCheck speed166 (Dynamic.columns col166) = true := by decide +kernel
theorem ok166 : Leaf.ValidTable speed166 (Dynamic.line 1753471968 1767106094) (Leaf.readCols (Dynamic.columns col166)) :=
  Dynamic.table code166 rows166

theorem code169 : Leaf.catalogCheck speed169 (Dynamic.columns col169) = true := by decide +kernel
theorem ok169 : Leaf.ValidTable speed169 (Dynamic.line 1756935072 1858063509) (Leaf.readCols (Dynamic.columns col169)) :=
  Dynamic.table code169 rows169

theorem code171 : Leaf.catalogCheck speed171 (Dynamic.columns col171) = true := by decide +kernel
theorem ok171 : Leaf.ValidTable speed171 (Dynamic.line 1769886097 2000000001) (Leaf.readCols (Dynamic.columns col171)) :=
  Dynamic.table code171 rows171

theorem code174 : Leaf.catalogCheck speed174 (Dynamic.columns col174) = true := by decide +kernel
theorem ok174 : Leaf.ValidTable speed174 (Dynamic.line 1775721097 1810299814) (Leaf.readCols (Dynamic.columns col174)) :=
  Dynamic.table code174 rows174

theorem code179 : Leaf.catalogCheck speed179 (Dynamic.columns col179) = true := by decide +kernel
theorem ok179 : Leaf.ValidTable speed179 (Dynamic.line 1794435844 2000000001) (Leaf.readCols (Dynamic.columns col179)) :=
  Dynamic.table code179 rows179

theorem code180 : Leaf.catalogCheck speed180 (Dynamic.columns col180) = true := by decide +kernel
theorem ok180 : Leaf.ValidTable speed180 (Dynamic.line 1798674207 1800341330) (Leaf.readCols (Dynamic.columns col180)) :=
  Dynamic.table code180 rows180

theorem code183 : Leaf.catalogCheck speed183 (Dynamic.columns col183) = true := by decide +kernel
theorem ok183 : Leaf.ValidTable speed183 (Dynamic.line 1805321416 1830624325) (Leaf.readCols (Dynamic.columns col183)) :=
  Dynamic.table code183 rows183

theorem code185 : Leaf.catalogCheck speed185 (Dynamic.columns col185) = true := by decide +kernel
theorem ok185 : Leaf.ValidTable speed185 (Dynamic.line 1809004366 1829889833) (Leaf.readCols (Dynamic.columns col185)) :=
  Dynamic.table code185 rows185

theorem code192 : Leaf.catalogCheck speed192 (Dynamic.columns col192) = true := by decide +kernel
theorem ok192 : Leaf.ValidTable speed192 (Dynamic.line 1829889832 1856474293) (Leaf.readCols (Dynamic.columns col192)) :=
  Dynamic.table code192 rows192

theorem code197 : Leaf.catalogCheck speed197 (Dynamic.columns col197) = true := by decide +kernel
theorem ok197 : Leaf.ValidTable speed197 (Dynamic.line 1843574512 1886999466) (Leaf.readCols (Dynamic.columns col197)) :=
  Dynamic.table code197 rows197

theorem code206 : Leaf.catalogCheck speed206 (Dynamic.columns col206) = true := by decide +kernel
theorem ok206 : Leaf.ValidTable speed206 (Dynamic.line 1894404123 1910174596) (Leaf.readCols (Dynamic.columns col206)) :=
  Dynamic.table code206 rows206

theorem code208 : Leaf.catalogCheck speed208 (Dynamic.columns col208) = true := by decide +kernel
theorem ok208 : Leaf.ValidTable speed208 (Dynamic.line 1987534738 2000000001) (Leaf.readCols (Dynamic.columns col208)) :=
  Dynamic.table code208 rows208

theorem okPage0 : ∀ k, ∃ B, Leaf.ValidTable (words0 k) (Dynamic.line (leftEnds0 k) (rightEnds0 k)) B
  | 0 => ⟨_,ok0⟩
  | 1 => ⟨_,ok1⟩
  | 2 => ⟨_,ExactPrime.ok0⟩
  | 3 => ⟨_,ExactBroad.ok0⟩
  | 4 => ⟨_,ExactPrime.ok1⟩
  | 5 => ⟨_,ExactPrime.ok2⟩
  | 6 => ⟨_,ExactUpper.ok3⟩
  | 7 => ⟨_,ExactPrime.ok3⟩
  | 8 => ⟨_,ExactBroad.ok4⟩
  | 9 => ⟨_,ExactBroad.ok5⟩
  | 10 => ⟨_,ExactUpper.ok6⟩
  | 11 => ⟨_,ExactUpper.ok7⟩
  | 12 => ⟨_,ExactUpper.ok8⟩
  | 13 => ⟨_,ExactNorth.ok5⟩
  | 14 => ⟨_,ExactBroad.ok9⟩
  | 15 => ⟨_,ExactPrime.ok5⟩
  | _+16 => ⟨_,ok0⟩

theorem okPage1 : ∀ k, ∃ B, Leaf.ValidTable (words1 k) (Dynamic.line (leftEnds1 k) (rightEnds1 k)) B
  | 0 => ⟨_,ExactPrime.ok6⟩
  | 1 => ⟨_,ExactSmall05.ok17⟩
  | 2 => ⟨_,ExactUpper.ok12⟩
  | 3 => ⟨_,ExactCentral.ok8⟩
  | 4 => ⟨_,ExactSmall05.ok20⟩
  | 5 => ⟨_,ExactCentral.ok9⟩
  | 6 => ⟨_,ok22⟩
  | 7 => ⟨_,ExactPrime.ok7⟩
  | 8 => ⟨_,ExactPrime.ok8⟩
  | 9 => ⟨_,ExactUpper.ok16⟩
  | 10 => ⟨_,ExactUpper.ok17⟩
  | 11 => ⟨_,ExactPrime.ok9⟩
  | 12 => ⟨_,ExactPrime.ok10⟩
  | 13 => ⟨_,ExactUpper.ok20⟩
  | 14 => ⟨_,ExactPrime.ok11⟩
  | 15 => ⟨_,ExactBroad.ok20⟩
  | _+16 => ⟨_,ExactPrime.ok6⟩

theorem okPage2 : ∀ k, ∃ B, Leaf.ValidTable (words2 k) (Dynamic.line (leftEnds2 k) (rightEnds2 k)) B
  | 0 => ⟨_,ExactSmall02.ok33⟩
  | 1 => ⟨_,ExactUpper.ok23⟩
  | 2 => ⟨_,ExactPrime.ok13⟩
  | 3 => ⟨_,ExactPrime.ok15⟩
  | 4 => ⟨_,ExactNorth.ok17⟩
  | 5 => ⟨_,ExactSmall04.ok39⟩
  | 6 => ⟨_,ExactPrime.ok16⟩
  | 7 => ⟨_,ok39⟩
  | 8 => ⟨_,ok40⟩
  | 9 => ⟨_,ok41⟩
  | 10 => ⟨_,ExactSmall06.ok53⟩
  | 11 => ⟨_,ExactUpper.ok33⟩
  | 12 => ⟨_,ExactSmall05.ok57⟩
  | 13 => ⟨_,ExactPrime.ok18⟩
  | 14 => ⟨_,ExactSmall07.ok20⟩
  | 15 => ⟨_,ExactSmall07.ok21⟩
  | _+16 => ⟨_,ExactSmall02.ok33⟩

theorem okPage3 : ∀ k, ∃ B, Leaf.ValidTable (words3 k) (Dynamic.line (leftEnds3 k) (rightEnds3 k)) B
  | 0 => ⟨_,ExactSmall07.ok22⟩
  | 1 => ⟨_,ExactSmall07.ok23⟩
  | 2 => ⟨_,ExactEast.ok23⟩
  | 3 => ⟨_,ExactNorth.ok24⟩
  | 4 => ⟨_,ExactBroad.ok32⟩
  | 5 => ⟨_,ExactPrime.ok19⟩
  | 6 => ⟨_,ExactUpper.ok37⟩
  | 7 => ⟨_,ExactPrime.ok20⟩
  | 8 => ⟨_,ExactUpper.ok39⟩
  | 9 => ⟨_,ExactUpper.ok40⟩
  | 10 => ⟨_,ok58⟩
  | 11 => ⟨_,ExactBroad.ok37⟩
  | 12 => ⟨_,ExactPrime.ok21⟩
  | 13 => ⟨_,ExactUpper.ok42⟩
  | 14 => ⟨_,ExactSmall07.ok32⟩
  | 15 => ⟨_,ExactSmall07.ok34⟩
  | _+16 => ⟨_,ExactSmall07.ok22⟩

theorem okPage4 : ∀ k, ∃ B, Leaf.ValidTable (words4 k) (Dynamic.line (leftEnds4 k) (rightEnds4 k)) B
  | 0 => ⟨_,ExactSmall07.ok35⟩
  | 1 => ⟨_,ExactPrime.ok22⟩
  | 2 => ⟨_,ExactBroad.ok41⟩
  | 3 => ⟨_,ExactUpper.ok44⟩
  | 4 => ⟨_,ExactSmall02.ok63⟩
  | 5 => ⟨_,ExactPrime.ok23⟩
  | 6 => ⟨_,ExactUpper.ok46⟩
  | 7 => ⟨_,ok71⟩
  | 8 => ⟨_,ExactUpper.ok47⟩
  | 9 => ⟨_,ok73⟩
  | 10 => ⟨_,ok74⟩
  | 11 => ⟨_,ExactSmall07.ok41⟩
  | 12 => ⟨_,ExactBroad.ok48⟩
  | 13 => ⟨_,ExactPrime.ok24⟩
  | 14 => ⟨_,ExactPrime.ok25⟩
  | 15 => ⟨_,ExactUpper.ok50⟩
  | _+16 => ⟨_,ExactSmall07.ok35⟩

theorem okPage5 : ∀ k, ∃ B, Leaf.ValidTable (words5 k) (Dynamic.line (leftEnds5 k) (rightEnds5 k)) B
  | 0 => ⟨_,ok80⟩
  | 1 => ⟨_,ok81⟩
  | 2 => ⟨_,ok82⟩
  | 3 => ⟨_,ExactPrime.ok26⟩
  | 4 => ⟨_,ExactBroad.ok53⟩
  | 5 => ⟨_,ok85⟩
  | 6 => ⟨_,ok86⟩
  | 7 => ⟨_,ExactBroad.ok54⟩
  | 8 => ⟨_,ExactPrime.ok27⟩
  | 9 => ⟨_,ExactBroad.ok56⟩
  | 10 => ⟨_,ExactBroad.ok57⟩
  | 11 => ⟨_,ExactUpper.ok55⟩
  | 12 => ⟨_,ExactUpper.ok56⟩
  | 13 => ⟨_,ExactNorth.ok35⟩
  | 14 => ⟨_,ok94⟩
  | 15 => ⟨_,ExactUpper.ok58⟩
  | _+16 => ⟨_,ok80⟩

theorem okPage6 : ∀ k, ∃ B, Leaf.ValidTable (words6 k) (Dynamic.line (leftEnds6 k) (rightEnds6 k)) B
  | 0 => ⟨_,ExactBroad.ok61⟩
  | 1 => ⟨_,ExactBroad.ok63⟩
  | 2 => ⟨_,ExactUpper.ok59⟩
  | 3 => ⟨_,ExactPrime.ok29⟩
  | 4 => ⟨_,ok100⟩
  | 5 => ⟨_,ExactSmall05.ok109⟩
  | 6 => ⟨_,ok102⟩
  | 7 => ⟨_,ok103⟩
  | 8 => ⟨_,ExactSmall05.ok111⟩
  | 9 => ⟨_,ExactPrime.ok31⟩
  | 10 => ⟨_,ExactNorth.ok39⟩
  | 11 => ⟨_,ExactUpper.ok64⟩
  | 12 => ⟨_,ExactSmall05.ok117⟩
  | 13 => ⟨_,ok109⟩
  | 14 => ⟨_,ok110⟩
  | 15 => ⟨_,ok111⟩
  | _+16 => ⟨_,ExactBroad.ok61⟩

theorem okPage7 : ∀ k, ∃ B, Leaf.ValidTable (words7 k) (Dynamic.line (leftEnds7 k) (rightEnds7 k)) B
  | 0 => ⟨_,ExactUpper.ok65⟩
  | 1 => ⟨_,ExactSmall02.ok98⟩
  | 2 => ⟨_,ExactUpper.ok66⟩
  | 3 => ⟨_,ok115⟩
  | 4 => ⟨_,ExactBroad.ok70⟩
  | 5 => ⟨_,ExactUpper.ok68⟩
  | 6 => ⟨_,ExactBroad.ok72⟩
  | 7 => ⟨_,ExactPrime.ok33⟩
  | 8 => ⟨_,ExactBroad.ok75⟩
  | 9 => ⟨_,ExactPrime.ok34⟩
  | 10 => ⟨_,ExactBroad.ok77⟩
  | 11 => ⟨_,ExactUpper.ok71⟩
  | 12 => ⟨_,ok124⟩
  | 13 => ⟨_,ok125⟩
  | 14 => ⟨_,ExactNorth.ok43⟩
  | 15 => ⟨_,ok127⟩
  | _+16 => ⟨_,ExactUpper.ok65⟩

theorem okPage8 : ∀ k, ∃ B, Leaf.ValidTable (words8 k) (Dynamic.line (leftEnds8 k) (rightEnds8 k)) B
  | 0 => ⟨_,ExactSmall07.ok61⟩
  | 1 => ⟨_,ExactSmall07.ok64⟩
  | 2 => ⟨_,ok130⟩
  | 3 => ⟨_,ExactPrime.ok35⟩
  | 4 => ⟨_,ExactBroad.ok81⟩
  | 5 => ⟨_,ExactUpper.ok76⟩
  | 6 => ⟨_,ExactSmall05.ok140⟩
  | 7 => ⟨_,ExactUpper.ok77⟩
  | 8 => ⟨_,ok136⟩
  | 9 => ⟨_,ExactUpper.ok78⟩
  | 10 => ⟨_,ExactUpper.ok79⟩
  | 11 => ⟨_,ExactSmall05.ok144⟩
  | 12 => ⟨_,ExactNorth.ok48⟩
  | 13 => ⟨_,ok141⟩
  | 14 => ⟨_,ExactUpper.ok83⟩
  | 15 => ⟨_,ExactUpper.ok84⟩
  | _+16 => ⟨_,ExactSmall07.ok61⟩

theorem okPage9 : ∀ k, ∃ B, Leaf.ValidTable (words9 k) (Dynamic.line (leftEnds9 k) (rightEnds9 k)) B
  | 0 => ⟨_,ExactNorth.ok49⟩
  | 1 => ⟨_,ExactPrime.ok40⟩
  | 2 => ⟨_,ok146⟩
  | 3 => ⟨_,ok147⟩
  | 4 => ⟨_,ExactPrime.ok42⟩
  | 5 => ⟨_,ok149⟩
  | 6 => ⟨_,ok150⟩
  | 7 => ⟨_,ok151⟩
  | 8 => ⟨_,ExactSmall07.ok77⟩
  | 9 => ⟨_,ok153⟩
  | 10 => ⟨_,ExactBroad.ok93⟩
  | 11 => ⟨_,ok155⟩
  | 12 => ⟨_,ok156⟩
  | 13 => ⟨_,ExactUpper.ok92⟩
  | 14 => ⟨_,ok158⟩
  | 15 => ⟨_,ExactBroad.ok97⟩
  | _+16 => ⟨_,ExactNorth.ok49⟩

theorem okPage10 : ∀ k, ∃ B, Leaf.ValidTable (words10 k) (Dynamic.line (leftEnds10 k) (rightEnds10 k)) B
  | 0 => ⟨_,ok160⟩
  | 1 => ⟨_,ExactUpper.ok93⟩
  | 2 => ⟨_,ok162⟩
  | 3 => ⟨_,ok163⟩
  | 4 => ⟨_,ok164⟩
  | 5 => ⟨_,ok165⟩
  | 6 => ⟨_,ok166⟩
  | 7 => ⟨_,ExactCentral.ok86⟩
  | 8 => ⟨_,ExactBroad.ok99⟩
  | 9 => ⟨_,ok169⟩
  | 10 => ⟨_,ExactSmall05.ok167⟩
  | 11 => ⟨_,ok171⟩
  | 12 => ⟨_,ExactUpper.ok96⟩
  | 13 => ⟨_,ExactUpper.ok97⟩
  | 14 => ⟨_,ok174⟩
  | 15 => ⟨_,ExactUpper.ok98⟩
  | _+16 => ⟨_,ok160⟩

theorem okPage11 : ∀ k, ∃ B, Leaf.ValidTable (words11 k) (Dynamic.line (leftEnds11 k) (rightEnds11 k)) B
  | 0 => ⟨_,ExactUpper.ok99⟩
  | 1 => ⟨_,ExactBroad.ok102⟩
  | 2 => ⟨_,ExactBroad.ok103⟩
  | 3 => ⟨_,ok179⟩
  | 4 => ⟨_,ok180⟩
  | 5 => ⟨_,ExactUpper.ok102⟩
  | 6 => ⟨_,ExactNorth.ok56⟩
  | 7 => ⟨_,ok183⟩
  | 8 => ⟨_,ExactBroad.ok105⟩
  | 9 => ⟨_,ok185⟩
  | 10 => ⟨_,ExactBroad.ok106⟩
  | 11 => ⟨_,ExactNorth.ok58⟩
  | 12 => ⟨_,ExactPrime.ok45⟩
  | 13 => ⟨_,ExactPrime.ok46⟩
  | 14 => ⟨_,ExactBroad.ok109⟩
  | 15 => ⟨_,ExactSmall07.ok90⟩
  | _+16 => ⟨_,ExactUpper.ok99⟩

theorem okPage12 : ∀ k, ∃ B, Leaf.ValidTable (words12 k) (Dynamic.line (leftEnds12 k) (rightEnds12 k)) B
  | 0 => ⟨_,ok192⟩
  | 1 => ⟨_,ExactNorth.ok62⟩
  | 2 => ⟨_,ExactBroad.ok110⟩
  | 3 => ⟨_,ExactPrime.ok48⟩
  | 4 => ⟨_,ExactBroad.ok111⟩
  | 5 => ⟨_,ok197⟩
  | 6 => ⟨_,ExactPrime.ok49⟩
  | 7 => ⟨_,ExactPrime.ok50⟩
  | 8 => ⟨_,ExactUpper.ok114⟩
  | 9 => ⟨_,ExactBroad.ok116⟩
  | 10 => ⟨_,ExactUpper.ok115⟩
  | 11 => ⟨_,ExactPrime.ok52⟩
  | 12 => ⟨_,ExactPrime.ok53⟩
  | 13 => ⟨_,ExactUpper.ok120⟩
  | 14 => ⟨_,ok206⟩
  | 15 => ⟨_,ExactPrime.ok54⟩
  | _+16 => ⟨_,ok192⟩

theorem okPage13 : ∀ k, ∃ B, Leaf.ValidTable (words13 k) (Dynamic.line (leftEnds13 k) (rightEnds13 k)) B
  | 0 => ⟨_,ok208⟩
  | 1 => ⟨_,ExactSmall07.ok93⟩
  | _+2 => ⟨_,ok208⟩

theorem pageValid : ∀ j, Lite.Valid (bankPage j)
  | 0 => okPage0
  | 1 => okPage1
  | 2 => okPage2
  | 3 => okPage3
  | 4 => okPage4
  | 5 => okPage5
  | 6 => okPage6
  | 7 => okPage7
  | 8 => okPage8
  | 9 => okPage9
  | 10 => okPage10
  | 11 => okPage11
  | 12 => okPage12
  | 13 => okPage13
  | _+14 => okPage0

theorem valid : Lite.Valid bank := fun i => pageValid (Nat.shiftRight i 4) (Nat.land i 15)

def records := (rowsBatch0 ++ (rowsBatch1 ++ (rowsBatch2 ++ (rowsBatch3 ++ []))))
theorem paid : Lite.All bank records := (Lite.append completed0 (Lite.append completed1 (Lite.append completed2 (Lite.append completed3 (show Lite.All bank [] from fun _ h => nomatch h)))))
def included := records.map Lite.key
theorem verified : Regrid.Verified included := Lite.verified (d := bank) valid paid
#print axioms verified

end
end Thomson18.Ordered.ExactSmall08
