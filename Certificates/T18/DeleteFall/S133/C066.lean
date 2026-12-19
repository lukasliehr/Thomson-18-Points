import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 273608 through 273620 of forest segment 133 (7 roots,
walk cost 471). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S133.C066
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨6,hex% "23fe495430a122150140a00c2a89a0007c01c129060029800d17b50c12c6551c8e63d60520c38244d204a78ba764a4495430a122150140a00c2a89a0007c01c12846010950d6f741a5218070b0510298b489af8448641dc1196898a3495430a122050140a00c2a89a0007c01c1294600000000000000000000000000000000000000000000000023fe495430a120150540a00caa09a0007c01c1284600000000000000000000000000000000000000000000000023fe495430a120150140a00caa89a0007c01c1294201c8119430242f3c1ab89584199112848d540ee1018f4ad8286a4954302122150540a00caa09a8803c05c114808"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨4,hex% "8495430a122150540a00caa8da8803c11c100a1884954302122150540a00caa8da8807c00c115c0884954302022150540a00caa8da88be000f800c1854954302022150540a00caa8da88bc001f801818"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "6495430a122150540a00caa89a0007c11c129460"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨2,hex% "84954302122150540a00caa8da8803c15c100a1854954302122150540a00caa8da8807c05c114808"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 7 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S133.C066
