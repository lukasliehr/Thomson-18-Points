import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 383254 through 383991 of forest segment 187 (59 roots,
walk cost 2869). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S187.C020
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨10,hex% "1bfe4150312028140500d702851454378016a8057000cb4240c2a83013cee88da41a0c40b20a73cb1580474b79ac2f4150312028140500d702851454370016a8057000411be255256861c0e33490681c411d2b520c3605f1816218784150310028140500d702851454378016a8057000702a9028b98f22c063a42d5c10a024ce1346479e2c09707031415030a029040500d702851554368202f0150800702a9028b98f22c063a42d5c10a024ce1346479e2c097f2cd2415030a029040500d702851554368002f0150800000000000000000000000000000000000000000000000017fe415030a029040500d602851554368202f0550801c161d2f008866962b52203285913bc83689c83240a82e3cd8c415030a029040500d602851554368002f05508008f11daa82e26705202a06c4ae076814c289c81c42f310ef8834114312128148500d502851454370005705a08006a0b9848c16f320a249c0d5a90e03530198472b2247871f85a4114312128148500d502851454358005705a08022941c102988b1b1ed509c18b0a12190383dca5a4e20356cc4a4114310128148500d502851454378005705a080"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "841d471a029140500d7028514542280690112f0084154702128148520d7028514542780155023050"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "7415451a029140520d70285145422806b011ab00"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨4,hex% "7415471a029140500d70285145432806a0112f0074154712128148500d70285145422806b01157008415471a029140500d70285145422806b0112f007415451a029140500d70285145422806b011af00"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨2,hex% "84150712128148500d70285145436802a011578064154712128148500d70285145432806a0115700"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨4,hex% "841d0712128148500d7028514543680117015088841d071a029140500d702851454368012f015080841d471a029140500d702851454368012b010508541d471a028140500d702851454368002b013508"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨3,hex% "8415051a029148520d30285145437801aa01d0808415451a029140520d702851454278023011ab00741d0712128148520d7028514543680055810188"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "74150512028148520d30285145437801aa01d580"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨1,hex% "74150512028140520d30285145437801ab01d580"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨1,hex% "7415051a029140520d70285145437801ab015080"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def data9 : Packet := ⟨2,hex% "7415051a029140500d70285145437801af0150807415451a029140500d70285145437801ab010508"⟩
theorem hit9 : Packet.valid table data9 = true := by decide +kernel

def data10 : Packet := ⟨1,hex% "5415451a028140500d70285145437801b5002b08"⟩
theorem hit10 : Packet.valid table data10 = true := by decide +kernel

def data11 : Packet := ⟨7,hex% "84150712128148500d702851454378015701408884150712028140500d702851454378016b80550874150712028140500d702851454378016a80570884154712029040500d702811454378012f0354408415071a029140500d702851454378012f01508084154712028140500d702851454378002b0175088415471a028140500d702851454378002b013508"⟩
theorem hit11 : Packet.valid table data11 = true := by decide +kernel

def data12 : Packet := ⟨1,hex% "74114712128148500d502851454378015705a080"⟩
theorem hit12 : Packet.valid table data12 = true := by decide +kernel

def data13 : Packet := ⟨1,hex% "74150712128148500d7028514543780155810308"⟩
theorem hit13 : Packet.valid table data13 = true := by decide +kernel

def data14 : Packet := ⟨6,hex% "8615c712128140500d702851454350014b0055087615c712128140500d702851454350001f0158088615c712028140500d702851454350012b0155088415c712028140500d702851454370012b0155088415c71a028140500d702851454370002b01350884114712128148520d502851454378015505a080"⟩
theorem hit14 : Packet.valid table data14 = true := by decide +kernel

def data15 : Packet := ⟨7,hex% "761d8312020108420d702851554403b12a015580861d431a021100400d702851554403b650012f00861d8712028140500d7028514540b4405a101708861d8712028140500d7028514540b4404b105508761d8712028140500d7028514540b4401f0058188619c51a028140500d70285145409a01a0902f107615c712128140500d702851454350015a001708"⟩
theorem hit15 : Packet.valid table data15 = true := by decide +kernel

def data16 : Packet := ⟨8,hex% "841d010a029140520d60285155436821ab055080841d010a029140520d70285155436821ab015080861d8312120108420d702851504403b15580aa20861d8312120100400d702851554403b10a805788861d8312120100400d702851554403b14a805708861d8312120100400d702851554403b15a801708761d8312120100400d702851554403b01f015888861d831a021100400d702851554403b12f015080"⟩
theorem hit16 : Packet.valid table data16 = true := by decide +kernel

def data17 : Packet := ⟨1,hex% "741d030a029140520d702851554368212b015080"⟩
theorem hit17 : Packet.valid table data17 = true := by decide +kernel

def data18 : Packet := ⟨1,hex% "741d030a029140520d602851554368212b055080"⟩
theorem hit18 : Packet.valid table data18 = true := by decide +kernel

def data19 : Packet := ⟨1,hex% "741d030a029140500d702851554368212f015080"⟩
theorem hit19 : Packet.valid table data19 = true := by decide +kernel

def data20 : Packet := ⟨1,hex% "641d030a029140500d602851554368212f055080"⟩
theorem hit20 : Packet.valid table data20 = true := by decide +kernel

def data21 : Packet := ⟨3,hex% "841d0302128148500d7028515543682117805088741d4302128148500d7028515543680157021050741d0302128148500d7028515543682117015088"⟩
theorem hit21 : Packet.valid table data21 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8,data9,data10,data11,data12,data13,data14,data15,data16,data17,data18,data19,data20,data21]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append ((single data8 hit8).append ((single data9 hit9).append ((single data10 hit10).append ((single data11 hit11).append ((single data12 hit12).append ((single data13 hit13).append ((single data14 hit14).append ((single data15 hit15).append ((single data16 hit16).append ((single data17 hit17).append ((single data18 hit18).append ((single data19 hit19).append ((single data20 hit20).append (single data21 hit21))))))))))))))))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 59 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S187.C020
