import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 130848 through 130856 of forest segment 63 (4 roots,
walk cost 354). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S063.C004
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨10,hex% "680b22f740e91280b218ad6a98b038864412208e27794594206954302122140540800e00f95032a001f8158000000000000000000000000000000000000000000000000023fe6954302122140540800e00f95032a001b8158000622bdc83a42a040915998d219cd00468531627963049e184186954302122140140800e00f95432a001f8158000000000000000000000000000000000000000000000000023fe6954302122140140800e00f95432a001b8158000000000000000000000000000000000000000000000000023fe6954302122140140800e00f95412a001f8158000000000000000000000000000000000000000000000000023fe6954302122140100800e00f95432a001f8158001c252cc101c684b1f169205204b1199cf3a14d0093062d394334954302122140540800e00fd5032a001f8158000000000000000000000000000000000000000000000000023fe4954302122140540800e00fd5032a001b8158000000000000000000000000000000000000000000000000023fe4954302122140140800e00ed5432a001f8158000000000000000000000000000000000000000000000000023fe4954302122140140800e00ed5432a001b815808"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "66954302122140540800e00fd5432a001f815808"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨3,hex% "86954302122140540800a00fd5432a015e8005c88695430a122140540800a00fd5432a011e8005c87695430a122140540800600fd5432a011d800ac8"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 4 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S063.C004
