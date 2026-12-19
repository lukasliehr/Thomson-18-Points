import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 378845 through 378879 of forest segment 184 (7 roots,
walk cost 798). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S184.C030
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨3,hex% "14e1a1717b60748881018ac62570501b13b902095e620cbc02669d4702028150400a01f80007a0b8000ba45440000000000000000000000000000000000000000000000001ffe69d4702028150400a01f80005a0b8100ba454400000000000000000000000000000000000000000000000023fe29d4702228150400a01f81006a0b8000ba45040"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "669d4702228150400a01f81007a0b8100ba45440"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨3,hex% "869d4702228150400a01f9500f80b0100b800d28869d4702228150400201f9500f20b01015a00ba0869d4702228150400601f9500b60a011283015a0"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "769d4702228150400a01f9102f002a200b801d28"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "769d4702228150400601f9502d000ac01b305028"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "869d4702228150400a01f8102d0005c454405d30"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append (single data4 hit4)))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 7 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S184.C030
