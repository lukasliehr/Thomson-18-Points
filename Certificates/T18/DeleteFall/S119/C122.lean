import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 245046 through 245065 of forest segment 119 (3 roots,
walk cost 474). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S119.C122
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨4,hex% "1ffe69d420a023140540a00ea288a8015c02510a8400d088cee7b52c52c81288087c16c520c7481b1195c22064888169d420a023140500a00ea28ca8015c02510a84002a2444848dc0796065b587714e9104705b00433d4d8a2d8d9b69d420a023140500a00e228ca8015c02510a840000000000000000000000000000000000000000000000001ffe49d420a023140540a00ea28ca8015c02510a840"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "769d430a022140540a00eaa8ca80950112101788"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "869d430a022140540a00eaa8ca80950116100788"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "869d420a023140540a00ea28ca8015c12511a840"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 3 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S119.C122
