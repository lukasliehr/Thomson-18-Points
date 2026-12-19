import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 190253 through 190271 of forest segment 92 (5 roots,
walk cost 866). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S092.C120
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨12,hex% "29220102bdcd544c7589833314940467838855bc028b6961c1495410a200140540a00e8289e00154195123d00000000000000000000000000000000000000000000000001bfe4954102220140540a40e8288a80d5415582a9200000000000000000000000000000000000000000000000017fe4954102220140540a40e8288a80d5005582a9200000000000000000000000000000000000000000000000017fe4954102220140540a40e8288a8055415502a9200000000000000000000000000000000000000000000000023fe4954102220140540a40a8288a8055415584a92010c0394579203889a1324eb3a56e2c00d144236290623c0e5614954102220140540a40a8288a8055415582a9200000000000000000000000000000000000000000000000023fe4954102220140540a00e8288a80d5415484ad000000000000000000000000000000000000000000000000017fe4954102220140540a00e8288a80d5415480ad200e9534a31110672dec8062008ca7710cf826286a98b102496624954102220140540a00e8288a80d5415480a9200000000000000000000000000000000000000000000000023fe4954102220140500a40e8288a80d5005582a9200000000000000000000000000000000000000000000000023fe4954102220140500a40e8288a8055415502a920000000000000000000000000000000000000000000000001bfe491410a220140540a00e8289a8055419582ad00"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "7495410a220140540a00e8289a8055419592ad207495410a221140540a00e8289f00554185921d20"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "6495410a220140540a00e8289e00554195923d20"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "8495410a220140540a00e8289f00554195921d20"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "74954102220140540a40e8288a80d5415586ad20"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append (single data3 hit3))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 5 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S092.C120
