import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 167112 through 167123 of forest segment 81 (7 roots,
walk cost 972). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S081.C121
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨5,hex% "7fe495c11a220140500a00e82942a27401b80007880000000000000000000000000000000000000000000000017fe495c11a220140500a00e82942a27401b4002b880000000000000000000000000000000000000000000000017fe495c11a220140500a00e82942a27401b4000f8810e61423209275357179a002047033ca74c50272d8a681c086c495c11a220140500a00e82942a2740194002b880000000000000000000000000000000000000000000000023fe495411a220140500a00e82940a37001b4000f88"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "7495c11a221140500a00e82942a37401ac000f888495c11a221140500a00e82942a37401ad000b88"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "8495c11a220140500a00e82942a37401b5802a88"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "7495c11a220140500a00e82942a37401b5002b88"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "6495c11a220140500a00e82942a37401b4002f88"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨2,hex% "7495c11a220140500a00e82942a37401ba0017887495c11a220140500a00e82942a37401bc000f88"⟩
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
end Thomson18.Deletion.Images.Fall.S081.C121
