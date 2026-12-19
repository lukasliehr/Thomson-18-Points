import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 284682 through 286042 of forest segment 139 (68 roots,
walk cost 2265). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S139.C000
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨9,hex% "23fe6954312022150140a00d2a82700a8101e0007880000000000000000000000000000000000000000000000013fe6954312020150540a00daa00700b8101e2007880000000000000000000000000000000000000000000000023fe6954312020150540a00daa00300b8101e200788000000000000000000000000000000000000000000000001ffe6954212022150140a00d2280740b811a84017a022c220d072da748ca20282f8b00b4c1423b90d2bcc408fcad02495c302022150540a00daa00380b8100e2007880000000000000000000000000000000000000000000000023fe495c302022150540a00daa00380b8100c200788209011f16396a28c28118ed645aa02d28810223b8c32be17533495c202022150540a00da080780b811a8400f8022432c70725aa614e00a04f8b00b49dc8508af341a1190d8d57495c202022150140a00da280780b811a8400f800000000000000000000000000000000000000000000000023fe4958202022150140a00da280780b811a8400f80"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨10,hex% "8695c11a022150540a00daa81680c8102e2007888695c11a023150540a00d2a0348305202d200b888695c11a022150540a00d2a034808a160a402fa07695c11a022150540a00d2a01580ca160a400fa08695c11a022150540a00d2a01480ca160a402fa08695c11a022150540a00daa805a08a11a0300ba07695c11a022150540a00daa804a08a11a0302ba08691c11a122150540a00da28b5008f00a84007908691c112122158540a00da28b500ab00a84007907691c31a022150540a00daa8b4009e000b800d18"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨4,hex% "7695c11a022150540a00d2a0368305202d200b887695c11a022150540a00daa82680d0102d200b887695c11a022150540a00daa82600d0103c200f887695c11a022150540a00daa82700d0101c200f88"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨4,hex% "7695c11a022150540a00daa8368005c0281025388695c11a022150540a00d2a0370305200f801c287695c11a022150540a00d2a0360305203c200f887695c11a022150540a00d2a0368305202c200f88"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨7,hex% "7695c11a022150540a00daa836001e100b800d187695c11a022150540a00daa836000e1028300f908695c11a022150540a00daa836001700343007907695c11a022150540a00daa83600168034300b908695c11a022150540a00daa8360007c0283014388695c11a022150540a00daa83680148025300b908695c11a022150540a00daa8368005c028300538"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨5,hex% "8695c312022150540a00daa801f00a11701028387695c31a022150540a00daa801700291341028388695c11a022150540a00daa837000d10079014188695c11a022150540a00daa8370005c00d101c287695c11a022150540a00daa836001c100f801c18"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "7695c312022150540a00daa805801a1170100fa0"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨3,hex% "7695c31a022150540a00d2a005a09a160a400ba07695c312022150540a00daa805809a1150100fa07695c312022150540a00daa805a09a1150100ba0"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨2,hex% "7695c312022150540a00daa80580b81014300fa07695c31a022150540a00d2a005809a160a400fa0"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨3,hex% "8695c31a022150540a00daa8078098100e2007887695c312022150540a00daa80780981150100fa08695c312022150540a00daa80580ba100b800d28"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def data9 : Packet := ⟨1,hex% "6695c212022150540a00da280780b811a8400fa0"⟩
theorem hit9 : Packet.valid table data9 = true := by decide +kernel

def data10 : Packet := ⟨3,hex% "8695c312022150540a00daa80340b810283017a08695c212022150540a00da280740b811a84017a08695c212022150540a00da2807c0b811a84007a0"⟩
theorem hit10 : Packet.valid table data10 = true := by decide +kernel

def data11 : Packet := ⟨3,hex% "7695c312022150540a00daa80780b8100f800c288695c312022150540a00daa80700b8100b801d287695c312022150540a00daa80380b81028300fa0"⟩
theorem hit11 : Packet.valid table data11 = true := by decide +kernel

def data12 : Packet := ⟨1,hex% "7695c312022150540a00daa80780b8100e200788"⟩
theorem hit12 : Packet.valid table data12 = true := by decide +kernel

def data13 : Packet := ⟨2,hex% "6695c312022150540a00daa82700a8100f801c287695c312022150540a00daa80700b8101e200788"⟩
theorem hit13 : Packet.valid table data13 = true := by decide +kernel

def data14 : Packet := ⟨8,hex% "7695c212022150540a00da282f00d4201c200f888695c212022150540a00da282f00d4201e2007888695c31a022150540a00daa8270007001c3007908695c31a022150540a00daa827000710143007908695c31a022150540a00daa8270003c00a3014388695c31a022150540a00daa8270005c00d101c288695c31a022150540a00d2a0270305201e2007887695c312022150540a00daa82700a8101e200788"⟩
theorem hit14 : Packet.valid table data14 = true := by decide +kernel

def data15 : Packet := ⟨4,hex% "7695c312022150540a00daa82f0003c014101a388695c312022150540a00daa82d002e100d100b888695c312022150540a00daa82d002e1007800e188695c312022150540a00daa82d002d1007901418"⟩
theorem hit15 : Packet.valid table data15 = true := by decide +kernel

def data16 : Packet := ⟨1,hex% "8695c312022150540a00daa82f0003c014300a38"⟩
theorem hit16 : Packet.valid table data16 = true := by decide +kernel

def data17 : Packet := ⟨4,hex% "8695c312122150540a00daa800f00a1158100a388695c312022150540a00daa82f000e100f800c187695c312022150540a00daa82f000e1007800e186695c312022150540a00daa82f000f0018300790"⟩
theorem hit17 : Packet.valid table data17 = true := by decide +kernel

def data18 : Packet := ⟨2,hex% "8695c312122150540a00daa80340ac1007a014288695c312122150540a00daa801c0ac10143007a0"⟩
theorem hit18 : Packet.valid table data18 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8,data9,data10,data11,data12,data13,data14,data15,data16,data17,data18]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append ((single data8 hit8).append ((single data9 hit9).append ((single data10 hit10).append ((single data11 hit11).append ((single data12 hit12).append ((single data13 hit13).append ((single data14 hit14).append ((single data15 hit15).append ((single data16 hit16).append ((single data17 hit17).append (single data18 hit18)))))))))))))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 68 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S139.C000
