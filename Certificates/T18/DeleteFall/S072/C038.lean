import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 149075 through 149111 of forest segment 72 (15 roots,
walk cost 1115). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S072.C038
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨3,hex% "23fe4154310122148140a00d7014142740057825820000000000000000000000000000000000000000000000001bfe4150312122148540a00d7014143740142c015880000000000000000000000000000000000000000000000023fe4150312122140540a00d7014143740102c05588"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨4,hex% "84150312122148540a00d70141432c1157c4a81074154312122148540a00d701414274015782583084154312122148540a00d701414270015782783074154312122148540a00d701414368115780a830"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨4,hex% "84150312122148540a00d7014142740157c2583084150312122148540a00d7014142700157c2783084150312122148540a00d7014143681157c0a83084150312122148540a00d7014143281157c4a830"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "74150312122148540a00d70141437c1142c05588"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨3,hex% "84150312122148540a40d70141437c10558140c884150312122148540a00d70141437c1143c0550884150312122148540a00d70141437c1102c055c8"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨2,hex% "74154312122148540a40d701414274015582583084154312122148540a40d7014142700155827830"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "64150312122148540a40d70141432c1155c4a810"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append (single data5 hit5))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 15 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S072.C038
