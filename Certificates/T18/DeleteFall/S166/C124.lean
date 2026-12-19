import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 340617 through 340641 of forest segment 166 (8 roots,
walk cost 473). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S166.C124
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨8,hex% "cc13943580a76a22f0a6042848e3c16d119114818f1a9a783a5190402121148100a88ba049a0095445541b8200000000000000000000000000000000000000000000000023fe5190402121148100a88b2049a0095445541b8200000000000000000000000000000000000000000000000017fe5190402120148120a88ba049a0095445501bc000000000000000000000000000000000000000000000000023fe5190402120148120a889a049a0095445541bc000000000000000000000000000000000000000000000000023fe5190402120148120a889a049a0095445501bc000000000000000000000000000000000000000000000000023fe5190402120148120a889a049a0095445441bc000264012b741ac394448a86f1a80b4a1826bcf0310258bab207b5190102121148520a8aaa149c022a207c0060281ea638e3300a45a60d0a2220962e23cf0309ab4a1801a8740835190102121148520a8aa8149c026a207c006028"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "85190502121148120a88aa049a809544d541ac2085190502121148120a88aa149a009544d441bc20"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "65190502121148120a88ba049a0095445541bc20"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨2,hex% "85190502121148520a8aaa049a026a200551bc2085190502121148520a8aaa049a826a200551ac20"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "75190502121148520a8aaa049e026a2005513c20"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨2,hex% "75190502121148520a8aba149c022a217c00602865190502121148520a8aaa149c026a217c006028"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append (single data4 hit4)))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 8 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S166.C124
