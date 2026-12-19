import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 353111 through 353460 of forest segment 172 (32 roots,
walk cost 1744). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S172.C017
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨7,hex% "488946d3b8cf0c00a4ac8c7990a600441c169705b1395d002e61d0302028150400a01d7018a8155012b405540000000000000000000000000000000000000000000000001bfe615410a029140420a01d701ca875400a9000b880000000000000000000000000000000000000000000000017fe6150302128140400e01d701ca8754010b4055401c72a4716b206785001288b624f15a80271608785a33100a0106150302128140400e01d701ca8754010b40550816c1248e8b5e6805402a06759d2c54225708081b42f311eb40b6150302128140400e01d701ca8754010b0055480ac4888e6bcd00c40a5a0673214c5c064788098b42e39406c716150302128140400e01d701ca8754010340550802b70cca2bc900444d620e93214f20e0c0082d5a5c589f410836150302028150400a01d701ca8155012b405540"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨3,hex% "761d0302128140400e01d701ca8555010f405448861d0302128140400e01d701ca8555011f405048861d4302128140400e01d701c08555015f045420"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨9,hex% "8615410a029140400e01d701ca875501a5002b088615410a029140400a01d701ca875501ad000b888615410a029140420e01d701ca875501a1002b087615410a029140420e01d701ca870501ab04a8107615410a029140420a01d701ca875501a9000b888615010a029140420e01d701ca875501ab01504086150102128148420e01d701ca875501a8015540861d0302128148400e01d701ca85550117405048861d0302128148400e01d701ca85550117015048"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨2,hex% "8615410a028140400e01d701ca875501b4002f088615410a028140400e01d701ca875501b5002b08"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "7615430a028140400e01d701ca8755002b013508"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨5,hex% "86154302128140400e01d701ca8741015f00aa1076154302128140400a01d701ca8755015d000b8876150302128140400e01d701ca8755005f0148487615030a028140400e01d701ca8755013f0150407615430a029140400a01d701ca8755012d000b88"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "66150302128140400e01d701ca8755010b405548"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨3,hex% "86150302128148420e01d701ca8741015540aa1076150302128148420e01d701ca8705015544a81086150302128148400e01d701ca8705015744a810"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨1,hex% "76150302128158420e01d701ca811506a0115540"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨5,hex% "761d0302028150400e01d701ca8155012b405548861d410a029150400a01d701ca815501ad000b88861d0102029150420e01d701ca815501ab01544086150302128158420e01d701ca81550680115540861d450a028150400e01d701ca811501b4002f08"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def data9 : Packet := ⟨1,hex% "7615010a029150420e01d301ca835501ab01d040"⟩
theorem hit9 : Packet.valid table data9 = true := by decide +kernel

def data10 : Packet := ⟨1,hex% "76150102029150420e01d701ca835501ab015440"⟩
theorem hit10 : Packet.valid table data10 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8,data9,data10]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append ((single data8 hit8).append ((single data9 hit9).append (single data10 hit10)))))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 32 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S172.C017
