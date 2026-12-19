import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 206022 through 206115 of forest segment 100 (18 roots,
walk cost 1941). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S100.C242
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨13,hex% "17fe69dc70a000140500a00e0a84aa0168134100b900000000000000000000000000000000000000000000000023fe69dc70a000140500a00e0a84aa0168134100b800000000000000000000000000000000000000000000000023fe69dc70a000140500a00e0a84aa0168114100b900000000000000000000000000000000000000000000000023fe69dc702020140500a00c8a90aa007c1141128081057060d230f132c4a1a40f4340f628c41452782c65704961a469dc700020140500840e8a90a209540558015200000000000000000000000000000000000000000000000017fe29dc70a020140500a00e8a942a0168114100b902055a1316bd8a310e008c4e645405a5e86b8a7818411929642f29dc70a020140500a00e8294aa0168114100b902055a1316bd8a310e008c4e645405a5e86b8a781841193104ca29dc70a020140500a00e8294aa0128114100b900000000000000000000000000000000000000000000000023fe29dc70a020140500a00e82948a0168114100b900000000000000000000000000000000000000000000000017fe29dc70a000140500a00e8a94aa0168134100b900000000000000000000000000000000000000000000000017fe29dc70a000140500a00e8a94aa0168114100b900000000000000000000000000000000000000000000000017fe29dc70a000140500a00e8a942a0168134000b900000000000000000000000000000000000000000000000023fe29dc70a000140500a00e8a942a0168114100b90"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "769dc50a020140500a00e8a94aa0dd0007801618"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "769dc70a020140500a00e8a94aa0154121911508"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨4,hex% "869dc70a020140500a00e8a94820154135905520869dc70a020140500a00e8a94a20154135901520869dc70a021140500a00e8a94820154125905520769dc702020140500a00e8a94aa0154121915508"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "769dc70a020140500a00e8a94aa0154130101598"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "769dc702020140500a00e8a94aa0154170101598"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "669dc702020140500a40e8a94a20954155801520"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨3,hex% "869dc702020140500a00e8a94aa015c170101518769dc70a020140500a00e8a94aa0148135100b90869dc70a020140500a00e8a94aa015c025113408"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨1,hex% "769dc70a020140500a00e8a94aa0948115100b90"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨2,hex% "869dc702020140500a00e8a94aa017c134115008769dc702020140500a00e8a94aa0948155100b90"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def data9 : Packet := ⟨1,hex% "769dc70a020140500a00e8a94aa007c114112818"⟩
theorem hit9 : Packet.valid table data9 = true := by decide +kernel

def data10 : Packet := ⟨1,hex% "869dc70a020140500a00e8a94aa007c134102818"⟩
theorem hit10 : Packet.valid table data10 = true := by decide +kernel

def data11 : Packet := ⟨1,hex% "669dc70a020140500a00e8a94aa0168134100b90"⟩
theorem hit11 : Packet.valid table data11 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8,data9,data10,data11]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append ((single data8 hit8).append ((single data9 hit9).append ((single data10 hit10).append (single data11 hit11))))))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 18 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S100.C242
