import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 245217 through 245222 of forest segment 119 (4 roots,
walk cost 1163). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S119.C178
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨7,hex% "1ffe69d4302122140500a00e2a0ca8003c05c100a18000000000000000000000000000000000000000000000001bfe49d430a122140540a00eaa8ca8003c01c100a18000000000000000000000000000000000000000000000001bfe49d430a122140540a00eaa8ca8001c01c100a180000000000000000000000000000000000000000000000023fe49d430a122140540a00eaa0ca8001c01c100a18000000000000000000000000000000000000000000000001bfe49d4302122140540a00eaa8ca8003c05c100a180000000000000000000000000000000000000000000000023fe29d430a122140540a00eaa0ca8001c01c100a18000000000000000000000000000000000000000000000001ffe29d4302120140540a00eaa8ca8001c05c100a18"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "769d4302122140540a00eaa8ca8007c11c115008"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "769d430a122140540a00eaa8ca8003c11c100a18"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "569d4302122140540a00eaa8ca8007c05c114808"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "169d4302122140540a00eaa8ca8003c15c100a18"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append (single data3 hit3))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 4 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S119.C178
