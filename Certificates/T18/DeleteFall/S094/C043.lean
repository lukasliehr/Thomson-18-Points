import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 193367 through 193463 of forest segment 94 (13 roots,
walk cost 1614). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S094.C043
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨9,hex% "23fe6954102222140500a40e8288a825401aa0055800000000000000000000000000000000000000000000000013fe691410a023140560a00e8284a825424a1802a880000000000000000000000000000000000000000000000023fe691410a023140560a00a8284a825424a1802a880000000000000000000000000000000000000000000000023fe6154102222140540a40e8288a825400aa8155000000000000000000000000000000000000000000000000023fe6154102220140540a40e828ca825400aa8155000000000000000000000000000000000000000000000000023fe495430a022140540a00e8288a8100310f84a8100000000000000000000000000000000000000000000000023fe491410a023140560a00e8288a830031aa84a8100000000000000000000000000000000000000000000000023fe491410a023140560a00e8288a810031aa84a8100000000000000000000000000000000000000000000000023fe291410a023140560a00a8284a825424a1802a88"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "7495410a023140560a40e828ca830031aa84a850"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "8495430a022140540a00e828ca8354303f813008"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "6495430a022140540a00e828ca8300313f84a850"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨4,hex% "7695410a223140540a00e828ca835400aa8185888695410a223140560a00e828ca835400aa8181888691410a223140560a00e828ca8354058180aa8884954302122148540a40e828ca83543055814088"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "66954102222140540a40e828ca835401aa815580"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨2,hex% "86910102023140560a40e828ca835425aa8554007695410a223140540a00e828ca835401a5002b88"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "66914102022140540a40e828ca835425aa815580"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨1,hex% "1691410a023140560a00e828ca835425a1002b88"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨1,hex% "1691410a023140560a00e828ca835425a1802a88"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append (single data8 hit8)))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 13 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S094.C043
