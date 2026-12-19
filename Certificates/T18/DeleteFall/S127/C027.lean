import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 261012 through 261067 of forest segment 127 (18 roots,
walk cost 1957). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S127.C027
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨6,hex% "1e11120952067038ad32d91036262044b629032b92f81c8f42f6954302002140540a00f288ca800dc158112a40000000000000000000000000000000000000000000000001bfe6954302002140540a00f288ca8007c158112a400000000000000000000000000000000000000000000000017fe4954302122140540a00daa8ca8005c01c1150080000000000000000000000000000000000000000000000023fe4954302122140540200faa0ca8003005c1007900000000000000000000000000000000000000000000000023fe4954302122140140a00daa8ca8009c058100a180000000000000000000000000000000000000000000000023fe4954302120140540a00faa0ca8005015c100790"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "86954302022140540a00faa8ca80be0007800e18"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨2,hex% "8695430a122140540a00faa8ca8005c00d111c0886954302022140540a00faa8ca80be000f800c18"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "66954302122140540a00faa8ca8005c01d115808"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨2,hex% "7695430a122140540a00faa8ca8005c11c10051886954302122140540a00faa8ca8005c11d115008"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "76954302122140540a00faa8ca8007c01c115808"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "76954302122140540a00faa8ca8007c11c115008"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨3,hex% "66954302122140540a00faa8ca8007c05c1148088695430a122140540a00faa8ca8007011c1007907695430a122140540a00faa8ca8003c11c100a18"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨2,hex% "76954302122140540a00faa8ca8007c15810141876954302122140540a00faa8ca8003c15c100a18"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨1,hex% "16954302122140540a00faa8ca8007015c100790"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def data9 : Packet := ⟨2,hex% "86954302122140540a00faa8ca800fc11811500886954302122140540a00faa8ca800fc018115808"⟩
theorem hit9 : Packet.valid table data9 = true := by decide +kernel

def data10 : Packet := ⟨1,hex% "76954302102140540a00fa88ca800fc158112a40"⟩
theorem hit10 : Packet.valid table data10 = true := by decide +kernel

def data11 : Packet := ⟨1,hex% "66954302122140540a00faa8ca800bc158100a18"⟩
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
end Thomson18.Deletion.Images.Fall.S127.C027
