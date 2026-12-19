import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 105507 through 106486 of forest segment 51 (64 roots,
walk cost 1628). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S051.C038
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨5,hex% "1ffe695c30a020110400a80a915003a55013e0007a006b43c40711b161ca64a830401cb49e021bcc42aa2d0b1dd091695c302120118400a80a855003a5500528015a81a153cf07250032cac11071031cb890cf525a728823823765bf695c302120118400a802855003a5500528015a82216986c2ac4a01dd0225e8890257b148100ce58da981c600885110602320118520ac0a8549e0a6a00a5008418000000000000000000000000000000000000000000000001bfe495c302120110400a80a855003b55015a8015a0"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨9,hex% "869dc10a021100400a80a95500395541ad000ba88699c10a021100420a80a95500395545a1202aa88699c10a021100420a80a95500395545a1002ba88699c10a021100420a80a95500395545a9000ba88699c10a021108400a80a95500395545aa0107a08699c10a020108400a80a95500395545aa0117a086998102020108420ac0a95520395545aa0555007511450a221110520ac0a854de0a21014294aa1075110702320118520ac0a854de0a6a01a5008418"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨11,hex% "869dc302120100400a80a955003955415a0017a8869dc302120100400a80a955003955415a8015a8869dc30a120100400a80a955003955411e0007a8869dc30a120100400a80a955003955400ba11d08869dc30a020100400a80a955003955413a0017a8869dc30a020100400a80a955003955413e0007a8869dc30a020100400a80a955003955413c000fa8869dc30a020100400a80a955003955413d000ba8869dc30a021100400a80a955003955412e0007a8869dc30a021100400a80a955003955412d000ba8869dc30a020100400a80a955003955402ba13508"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨11,hex% "8695c30a020100400a80a955003b55413e0007a88695c30a020100400a80a955003b55413c000fa88695c30a020100400a80a955003b55413d000ba88695c30a021100400a80a955003b55412e0007a88695c30a021100400a80a955003b55412d000ba88695c30a020100400a80a955003b55402ba135088695c10a021100400a80a955003b5541ae0007a88695c10a021100400a80a955003b5541ad000ba88695c10a021100400a80a955003b5541a5002ba88695c10a021100420a80a955003b5541a9000ba8869dc302120108400a80a95500395541528015a8"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨7,hex% "8691c10a021110420a80a955003b5505a1202aa88691c10a021110420a80a955003b5505a1002ba88691c10a021110420a80a955003b5505a9000ba88695c302120100400a80a955003b55415e0007a88695c30a120100400a80a955003b55411e0007a88695c30a120100400a80a955003b55400ba11d088695c30a020100400a80a955003b55413a0017a8"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨4,hex% "8695c10a021110400a80a955003b5501a5202aa88695c10a021110420a80a955003b5501a9000ba88691c10a021110420a80a955003b550581a0aa888691c10a021110420a80a955003b55058120aaa8"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "8695c10a021110400a80a955003b5501a5002ba8"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨4,hex% "8695c30a020110400a80a955003b55002ba135088695c10a021110400a80a955003b5501ae0007a88695c10a021110400a80a955003b5501ac000fa88695c10a021110400a80a955003b5501ad000ba8"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨3,hex% "8695c30a020110400a80a955003b55013d000ba88695c30a021110400a80a955003b55012e0007a88695c30a021110400a80a955003b55012d000ba8"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨1,hex% "8695c30a020110400a80a955003b55013c000fa8"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def data9 : Packet := ⟨3,hex% "8695c30a120110400a80a955003b55000ba11d088695c30a020110400a80a955003b55013a0017a88695c30a020110400a80a955003b55013e0007a8"⟩
theorem hit9 : Packet.valid table data9 = true := by decide +kernel

def data10 : Packet := ⟨4,hex% "8695c302120118400a80a955003b5501528015a88695c302120110400a80a955003b55015e0007a88695c302120110400a80a955003b55015a8015a87695c30a120110400a80a955003b55011e0007a8"⟩
theorem hit10 : Packet.valid table data10 = true := by decide +kernel

def data11 : Packet := ⟨5,hex% "8491c10a021110420a80a955003b75058120aaa88491c10a021110420a80a955003b7505a1202aa88491c10a021110420a80a955003b7505a1002ba88491c10a021110420a80a955003b7505a9000ba88491c10a020118400ac0a955003b7505aa0115a0"⟩
theorem hit11 : Packet.valid table data11 = true := by decide +kernel

def data12 : Packet := ⟨1,hex% "8491c10a021110420a80a955003b750581a0aa88"⟩
theorem hit12 : Packet.valid table data12 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8,data9,data10,data11,data12]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append ((single data8 hit8).append ((single data9 hit9).append ((single data10 hit10).append ((single data11 hit11).append (single data12 hit12)))))))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 64 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S051.C038
