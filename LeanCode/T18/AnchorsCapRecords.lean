import T18.AnchorsRecord
import T18.AnchorsCap0
import T18.AnchorsCap1
import T18.AnchorsCap2
import T18.AnchorsCap3
import T18.AnchorsCap4

noncomputable section
namespace Thomson18.Anchors
open Finset
set_option maxHeartbeats 3000000

namespace cap0
def h (n : ℕ) : ℝ := if n = 0 then (3101423268511/5000000000000) else if n = 1 then (1015472912149/2500000000000) else if n = 2 then (595249985099/2500000000000) else if n = 3 then (18617836463/156250000000) else if n = 4 then (464902863739/10000000000000) else if n = 5 then (112029484613/10000000000000) else if n = 6 then (5430944971/10000000000000) else if n = 7 then (232377833/5000000000000) else 0
def ws (n k : ℕ) : ℝ :=
  if n = 0 then (if k = 0 then (-2280362596756687/2000000000000000) else 0) else
  if n = 1 then (if k = 0 then (-1706285711670097/2500000000000000) else if k = 2 then (3189937083845129/50000000000000000) else 0) else
  if n = 2 then (if k = 0 then (-1360428814534983/4000000000000000) else if k = 2 then (275522554954559/6250000000000000) else 0) else
  if n = 3 then (if k = 0 then (-3065666797189259/25000000000000000) else if k = 2 then (4758417532210573/200000000000000000) else if k = 4 then (1762634481192373/250000000000000000) else 0) else
  if n = 4 then (if k = 0 then (-4244549429453539/250000000000000000) else if k = 2 then (9857792685921483/1000000000000000000) else if k = 4 then (758639891933581/250000000000000000) else 0) else
  if n = 5 then (if k = 0 then (921947830028567/100000000000000000) else if k = 2 then (1200496359352801/500000000000000000) else if k = 4 then (537873402453501/500000000000000000) else if k = 6 then (225410663817179/1000000000000000000) else 0) else
  if n = 6 then (if k = 0 then (1549351656089861/500000000000000000) else if k = 2 then (-106530906606049/1000000000000000000) else if k = 4 then (16306232719699/125000000000000000) else if k = 6 then (3829019793119/62500000000000000) else 0) else
  if n = 7 then (if k = 0 then (-42778502961/244140625000000) else if k = 2 then (-12954097900503/1000000000000000000) else if k = 4 then (-2079090172659/1000000000000000000) else if k = 6 then (1890788439039/500000000000000000) else if k = 8 then (1030845196867/1000000000000000000) else 0) else 0
theorem minor_eq (x : ℝ) : minor 8 (69506011659/80000000000) h x = cap0 x := by
  unfold minor
  rw [sum_range_succ _ 7, sum_range_succ _ 6, sum_range_succ _ 5, sum_range_succ _ 4, sum_range_succ _ 3, sum_range_succ _ 2, sum_range_succ _ 1, sum_range_succ _ 0, sum_range_zero]
  norm_num [h,cap0]
  ring
def cert : Record where
  d := 8
  b := (69506011659/80000000000)
  h := h
  c := (769822925041/2500000000000)
  ws := ws
  lower := fun r hr hu => by simpa only [minor_eq, add_zero] using bound r hr hu
  signs := fun n hn => by
    have hlt := mem_range.mp hn
    interval_cases n <;> norm_num [h,ws]
  opening := by norm_num
end cap0

namespace cap1
def h (n : ℕ) : ℝ := if n = 0 then (6193453609603/10000000000000) else if n = 1 then (2024647392463/5000000000000) else if n = 2 then (2367213484971/10000000000000) else if n = 3 then (1178077672093/10000000000000) else if n = 4 then (226759646231/5000000000000) else if n = 5 then (13035144763/1250000000000) else if n = 6 then (549855853/2500000000000) else if n = 7 then (109488849/5000000000000) else 0
def ws (n k : ℕ) : ℝ :=
  if n = 0 then (if k = 0 then (-11719993198766017/10000000000000000) else 0) else
  if n = 1 then (if k = 0 then (-221097961435897/312500000000000) else if k = 2 then (-1684991038785853/100000000000000000) else 0) else
  if n = 2 then (if k = 0 then (-7042031757852727/20000000000000000) else if k = 2 then (-352114959995439/50000000000000000) else 0) else
  if n = 3 then (if k = 0 then (-3086643141644409/25000000000000000) else if k = 2 then (-2406155015026017/1000000000000000000) else if k = 4 then (3855958924829899/1000000000000000000) else 0) else
  if n = 4 then (if k = 0 then (-1917005039760867/125000000000000000) else if k = 2 then (-308212963658773/1000000000000000000) else if k = 4 then (1582855071783213/1000000000000000000) else 0) else
  if n = 5 then (if k = 0 then (2266317086480759/200000000000000000) else if k = 2 then (164782658994733/1000000000000000000) else if k = 4 then (109799059279817/250000000000000000) else if k = 6 then (37081606998967/500000000000000000) else 0) else
  if n = 6 then (if k = 0 then (264736051727431/200000000000000000) else if k = 2 then (1025652177521/200000000000000000) else if k = 4 then (8654399315923/250000000000000000) else if k = 6 then (10005706453359/500000000000000000) else 0) else
  if n = 7 then (if k = 0 then (-2380681110589/25000000000000000) else if k = 2 then (-1069579279299/1000000000000000000) else if k = 4 then (-1179569469479/1000000000000000000) else if k = 6 then (71299575021/62500000000000000) else if k = 8 then (406455403249/1000000000000000000) else 0) else 0
theorem minor_eq (x : ℝ) : minor 8 (4342255897259/5000000000000) h x = cap1 x := by
  unfold minor
  rw [sum_range_succ _ 7, sum_range_succ _ 6, sum_range_succ _ 5, sum_range_succ _ 4, sum_range_succ _ 3, sum_range_succ _ 2, sum_range_succ _ 1, sum_range_succ _ 0, sum_range_zero]
  norm_num [h,cap1]
  ring
def cert : Record where
  d := 8
  b := (4342255897259/5000000000000)
  h := h
  c := (2310202589057/10000000000000)
  ws := ws
  lower := fun r hr hu => by simpa only [minor_eq, add_zero] using bound r hr hu
  signs := fun n hn => by
    have hlt := mem_range.mp hn
    interval_cases n <;> norm_num [h,ws]
  opening := by norm_num
end cap1

namespace cap2
def h (n : ℕ) : ℝ := if n = 0 then (619121522717/1000000000000) else if n = 1 then (404619718991/1000000000000) else if n = 2 then (2363699666937/10000000000000) else if n = 3 then (23485142077/200000000000) else if n = 4 then (112471151217/2500000000000) else if n = 5 then (101311303631/10000000000000) else if n = 6 then (119811151/2000000000000) else if n = 7 then (4881977/500000000000) else 0
def ws (n k : ℕ) : ℝ :=
  if n = 0 then (if k = 0 then (-7447074656509/6250000000000) else 0) else
  if n = 1 then (if k = 0 then (-1805229107892323/2500000000000000) else if k = 2 then (-1257264791269373/20000000000000000) else 0) else
  if n = 2 then (if k = 0 then (-17906138870553323/50000000000000000) else if k = 2 then (-3578872994443047/100000000000000000) else 0) else
  if n = 3 then (if k = 0 then (-6154461610372951/50000000000000000) else if k = 2 then (-17320728868833627/1000000000000000000) else if k = 4 then (146841724431483/62500000000000000) else 0) else
  if n = 4 then (if k = 0 then (-13992527252778933/1000000000000000000) else if k = 2 then (-6093649180412641/1000000000000000000) else if k = 4 then (37537580782909/40000000000000000) else 0) else
  if n = 5 then (if k = 0 then (9971216640331/800000000000000) else if k = 2 then (-1084883201990021/1000000000000000000) else if k = 4 then (90611444074943/500000000000000000) else if k = 6 then (22053705398661/1000000000000000000) else 0) else
  if n = 6 then (if k = 0 then (364155957234763/1000000000000000000) else if k = 2 then (11440241304901/1000000000000000000) else if k = 4 then (2909645541267/500000000000000000) else if k = 6 then (2306070590259/500000000000000000) else 0) else
  if n = 7 then (if k = 0 then (-23165715470817/500000000000000000) else if k = 2 then (532252433321/500000000000000000) else if k = 4 then (-42844788383/100000000000000000) else if k = 6 then (71439554357/250000000000000000) else if k = 8 then (87339271297/500000000000000000) else 0) else 0
theorem minor_eq (x : ℝ) : minor 8 (8683533908143/10000000000000) h x = cap2 x := by
  unfold minor
  rw [sum_range_succ _ 7, sum_range_succ _ 6, sum_range_succ _ 5, sum_range_succ _ 4, sum_range_succ _ 3, sum_range_succ _ 2, sum_range_succ _ 1, sum_range_succ _ 0, sum_range_zero]
  norm_num [h,cap2]
  ring
def cert : Record where
  d := 8
  b := (8683533908143/10000000000000)
  h := h
  c := (372696939239/2000000000000)
  ws := ws
  lower := fun r hr hu => by simpa only [minor_eq, add_zero] using bound r hr hu
  signs := fun n hn => by
    have hlt := mem_range.mp hn
    interval_cases n <;> norm_num [h,ws]
  opening := by norm_num
end cap2

namespace cap3
def h (n : ℕ) : ℝ := if n = 0 then (193482321523/312500000000) else if n = 1 then (100968120569/250000000000) else if n = 2 then (294485952473/1250000000000) else if n = 3 then (587596522589/5000000000000) else if n = 4 then (456788183683/10000000000000) else if n = 5 then (26926957553/2500000000000) else if n = 6 then (0/1) else if n = 7 then (0/1) else if n = 8 then (16837273169/10000000000000) else if n = 9 then (17317855597/10000000000000) else if n = 10 then (7357458419/10000000000000) else 0
def ws (n k : ℕ) : ℝ :=
  if n = 0 then (if k = 0 then (-3008804704596083/2500000000000000) else 0) else
  if n = 1 then (if k = 0 then (-3635029171632129/5000000000000000) else if k = 2 then (-8790380961758809/100000000000000000) else 0) else
  if n = 2 then (if k = 0 then (-1803392203090643/5000000000000000) else if k = 2 then (-10272748214675767/200000000000000000) else 0) else
  if n = 3 then (if k = 0 then (-1511778673528903/12500000000000000) else if k = 2 then (-25500570781514343/1000000000000000000) else if k = 4 then (654776183199179/500000000000000000) else 0) else
  if n = 4 then (if k = 0 then (-3065426508336869/200000000000000000) else if k = 2 then (-9582492357029087/1000000000000000000) else if k = 4 then (461751171477731/1000000000000000000) else 0) else
  if n = 5 then (if k = 0 then (973202659885473/62500000000000000) else if k = 2 then (-211645184979577/100000000000000000) else if k = 4 then (80560586729101/500000000000000000) else if k = 6 then (-3731427357049/1000000000000000000) else 0) else
  if n = 8 then (if k = 0 then (-1258945629805497/250000000000000000) else if k = 2 then (-47727730588011/250000000000000000) else if k = 4 then (1228009738101/500000000000000000) else if k = 6 then (115455910707/1000000000000000000) else if k = 8 then (57872026827/1000000000000000000) else 0) else
  if n = 9 then (if k = 0 then (474216034163129/200000000000000000) else if k = 2 then (-14749302944529/62500000000000000) else if k = 4 then (-5023895860739/1000000000000000000) else if k = 6 then (-5139144097/200000000000000000) else if k = 8 then (581418153/12500000000000000) else if k = 10 then (31126489/20000000000000000) else 0) else
  if n = 10 then (if k = 0 then (95595884993063/1000000000000000000) else if k = 2 then (-20700977765177/500000000000000000) else if k = 4 then (-643975284679/1000000000000000000) else if k = 6 then (-14084148957/250000000000000000) else if k = 8 then (2454528489/200000000000000000) else if k = 10 then (20625103/125000000000000000) else 0) else 0
theorem minor_eq (x : ℝ) : minor 11 (108595649533/125000000000) h x = cap3 x := by
  unfold minor
  rw [sum_range_succ _ 10, sum_range_succ _ 9, sum_range_succ _ 8, sum_range_succ _ 7, sum_range_succ _ 6, sum_range_succ _ 5, sum_range_succ _ 4, sum_range_succ _ 3, sum_range_succ _ 2, sum_range_succ _ 1, sum_range_succ _ 0, sum_range_zero]
  norm_num [h,cap3]
  ring
def cert : Record where
  d := 11
  b := (108595649533/125000000000)
  h := h
  c := (813104762827/5000000000000)
  ws := ws
  lower := fun r hr hu => by simpa only [minor_eq, add_zero] using bound r hr hu
  signs := fun n hn => by
    have hlt := mem_range.mp hn
    interval_cases n <;> norm_num [h,ws]
  opening := by norm_num
end cap3

namespace cap4
def h (n : ℕ) : ℝ := if n = 0 then (6189600673663/10000000000000) else if n = 1 then (807240533313/2000000000000) else if n = 2 then (2353305301839/10000000000000) else if n = 3 then (293266151503/2500000000000) else if n = 4 then (91105143323/2000000000000) else if n = 5 then (53598572339/5000000000000) else if n = 6 then (0/1) else if n = 7 then (0/1) else if n = 8 then (16789417543/10000000000000) else if n = 9 then (8574996257/5000000000000) else if n = 10 then (7282757747/10000000000000) else 0
def ws (n k : ℕ) : ℝ :=
  if n = 0 then (if k = 0 then (-297260609514091/250000000000000) else 0) else
  if n = 1 then (if k = 0 then (-7168064189626469/10000000000000000) else if k = 2 then (-137270777333467/2500000000000000) else 0) else
  if n = 2 then (if k = 0 then (-223358634479889/625000000000000) else if k = 2 then (-1196365273844327/40000000000000000) else 0) else
  if n = 3 then (if k = 0 then (-1523247167805501/12500000000000000) else if k = 2 then (-2704199129715341/200000000000000000) else if k = 4 then (571793398563701/250000000000000000) else 0) else
  if n = 4 then (if k = 0 then (-2133612530236347/125000000000000000) else if k = 2 then (-54486785295687/12500000000000000) else if k = 4 then (413360062835867/500000000000000000) else 0) else
  if n = 5 then (if k = 0 then (2948196120057691/200000000000000000) else if k = 2 then (-48133703054827/62500000000000000) else if k = 4 then (285160673993759/1000000000000000000) else if k = 6 then (-6886786808697/500000000000000000) else 0) else
  if n = 8 then (if k = 0 then (-1053155994306773/200000000000000000) else if k = 2 then (-72061903672261/1000000000000000000) else if k = 4 then (2174030435321/250000000000000000) else if k = 6 then (296811878681/1000000000000000000) else if k = 8 then (90209822923/1000000000000000000) else 0) else
  if n = 9 then (if k = 0 then (370126934631787/200000000000000000) else if k = 2 then (-19729483223761/125000000000000000) else if k = 4 then (-2291919381983/1000000000000000000) else if k = 6 then (-3095001179/7812500000000000) else if k = 8 then (103115456751/1000000000000000000) else if k = 10 then (10700913753/1000000000000000000) else 0) else
  if n = 10 then (if k = 0 then (-96253176591017/1000000000000000000) else if k = 2 then (-979502702011/62500000000000000) else if k = 4 then (894757631253/500000000000000000) else if k = 6 then (-124810818703/500000000000000000) else if k = 8 then (2776523773/200000000000000000) else if k = 10 then (398248879/250000000000000000) else 0) else 0
theorem minor_eq (x : ℝ) : minor 11 (4343494026483/5000000000000) h x = cap4 x := by
  unfold minor
  rw [sum_range_succ _ 10, sum_range_succ _ 9, sum_range_succ _ 8, sum_range_succ _ 7, sum_range_succ _ 6, sum_range_succ _ 5, sum_range_succ _ 4, sum_range_succ _ 3, sum_range_succ _ 2, sum_range_succ _ 1, sum_range_succ _ 0, sum_range_zero]
  norm_num [h,cap4]
  ring
def cert : Record where
  d := 11
  b := (4343494026483/5000000000000)
  h := h
  c := (98424159051/500000000000)
  ws := ws
  lower := fun r hr hu => by simpa only [minor_eq, add_zero] using bound r hr hu
  signs := fun n hn => by
    have hlt := mem_range.mp hn
    interval_cases n <;> norm_num [h,ws]
  opening := by norm_num
end cap4
end Thomson18.Anchors
