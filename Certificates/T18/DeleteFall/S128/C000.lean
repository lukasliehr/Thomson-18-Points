import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 262155 through 262248 of forest segment 128 (13 roots,
walk cost 1931). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S128.C000
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨4,hex% "a15990020947831ed8a5c319ca1219e91350e8ac0a833a654b695c31a022140500a00faa0018098100ba0052819152cee6bcb022408184468214c5c5cf311a049c6111452429695c31a022140500a00fa88058098100ba00528000000000000000000000000000000000000000000000001ffe695c31a022140500a00fa8805808a100ba005280000000000000000000000000000000000000000000000023fe695c31a022140500a00ea8801809a100ba00528"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "8695c31a023140540a00faa80170029124102838"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "7695c31a022140540a00faa80170029134102838"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨3,hex% "8695c31a023140540a00faa801a0921028300ba08695c31a022140540a00faa805a0921114100ba08695c31a022140540a00faa805a0121134100ba0"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "7695c31a022140540a00faa801f00a1130102838"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "8695c21a022140540a00fa2805a09a11a8400ba0"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "8695c21a022140540a00fa2805809a11a8400fa0"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "7695c31a022140540a00faa801a09a1028300ba0"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨1,hex% "7695c31a022140540a00faa801809a1028300fa0"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨1,hex% "7695c31a022140540a00faa801c09a10283007a0"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def data9 : Packet := ⟨1,hex% "7695c31a022140540a00faa80580981014300fa0"⟩
theorem hit9 : Packet.valid table data9 = true := by decide +kernel

def data10 : Packet := ⟨1,hex% "6695c31a022140540a00faa805809a100ba00528"⟩
theorem hit10 : Packet.valid table data10 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8,data9,data10]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append ((single data8 hit8).append ((single data9 hit9).append (single data10 hit10)))))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 13 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S128.C000
