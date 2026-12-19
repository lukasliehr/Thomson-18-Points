import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 165803 through 165810 of forest segment 80 (5 roots,
walk cost 743). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S080.C016
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨9,hex% "1ffe6918112021140520a40e82942a25425a88154002051b44660620711ea5a1274c4a772c640880c819ed522440816118112021140520a40e82942a25425aa055400130700cb2306d1450f504e53408f429838942d02d2713afb4606118112021140520a40e82942a25425a8855400000000000000000000000000000000000000000000000001bfe6118112021140520a40e82902a35425aa055400000000000000000000000000000000000000000000000001ffe6118112021140520a40e82902a35425a88554000000000000000000000000000000000000000000000000017fe6118112021140520a40e02942a35425aa055400000000000000000000000000000000000000000000000001ffe6118112021140520a40e02942a35425a88554001ae4012b1a8912c0cf604e24189088d8a6bc253a56013bbbd576118112021140520a40e02942a15425aa055400000000000000000000000000000000000000000000000001ffe6118112021100520a40e82902a35425aa055400"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "8691c112020148500a00e82942a35425aa015780"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "5691c11a020148500a40e82942a35425aa011580"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "6691c11a020148500a00e82942a35425aa011780"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "86918112021140520a40e82942a35425aa855400"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "86918112020140520a40e82942a35425aa855500"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append (single data4 hit4)))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 5 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S080.C016
