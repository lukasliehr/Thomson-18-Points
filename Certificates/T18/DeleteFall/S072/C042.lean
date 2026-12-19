import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 149115 through 149502 of forest segment 72 (29 roots,
walk cost 1292). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S072.C042
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨4,hex% "13fe415c31a220140540a00d701414274000f8134080cb134907b147485002b8710316272a09395111b42f3104f882415c30a222140540a00d701414274000f8134080000000000000000000000000000000000000000000000023fe415c30a222140500a00d701414274000f8134080000000000000000000000000000000000000000000000023fe415c30a222140140a00d701414274000f813408"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "64150312122148540a40d7014142740155c25830"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨2,hex% "84150312122148540a40d70141437c1141c0550884150312122148540a40d7014142741155c25030"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨6,hex% "8415c31a023140540a00d7014142700268312f808415c11a023140560a00d701414270026831ab8074150312122148560a40d701414274015542583084150312122148560a40d701414270015542783084150312122148560a40d70141432c115544a81084150312122148540a40d70141437c1101c05548"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "84158312122148540a40d70141427002683155c0"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨8,hex% "8415c11a223140540a00d70141437401a5802a888415c11a223140560a00d70141437401a1802a8884158112223140560a00d70141437401ab8154408415c11a222140540a00d70141437401aa8115888415c11a222140540a40d70141437401aa81158074158112222140560a40d70141437401aa81554084158112223140560a40d70141437401aa81544084158112223140560a40d30141437401aa81d440"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨5,hex% "8415c31a222140540a00d701414374012a8115887415c31a223140540a00d701414374002a8125888415c11a222140540a00d70141437401b4002f888415c11a222140540a00d70141437401b5002b887415c11a223140540a00d70141437401a5002b88"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨3,hex% "84158312222140560a00d701414374012b8155407415c31a222140540a00d701414374002b81350884158312222140560a40d701414374012a815540"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨2,hex% "7415c31a222140540a00d701414374002f81340884158312223140560a00d701414374012b815440"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨1,hex% "84158312223140540a00d701414374012f815440"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append (single data8 hit8)))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 29 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S072.C042
