import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 130865 through 131065 of forest segment 63 (17 roots,
walk cost 355). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S063.C006
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨0,hex% "0"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨10,hex% "5691c112122140540800e00fd542d4015a0017888691c112122140540800a00fd542d4015e8005c88691c112122148540800a00fd542d401568005c86691c112122140540800600fd542d40155810ac88611c11a122140540800e00fd542d40540111f8076954312122140540800e00fd54328000f815c088695431a023140540800e00fd54328012c000f888695411a023140540800e00fd5432801a4002f888695411a023140540800e00fd5432801a5002b8886954302122140540800600fd5432a0155810ac8"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨4,hex% "6691c11a023140540800e00fd542d4000f810c188691c11a122140540800e00fd542d4011c000f888691c11a122140540800e00fd542d4011e0007887691c11a122140540800a00fd542d4011e8005c8"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨3,hex% "8695c11a022140540800600fd540d40115900ad88695c11a023140540800600fd540540185900ad88691c11a123140540800a00fd542d4010e8005c8"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 17 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S063.C006
