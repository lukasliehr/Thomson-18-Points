import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 155721 through 155724 of forest segment 76 (4 roots,
walk cost 194). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S076.C020
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨5,hex% "1bfe4154118022140540a00d70145437801b8001f80000000000000000000000000000000000000000000000001bfe4154118022140540a00d70145427811b8001f800000000000000000000000000000000000000000000000017fe4154112022140540a00d70145437801b8001f800000000000000000000000000000000000000000000000017fe4154112022140540a00d70145427811b8001f800000000000000000000000000000000000000000000000023fe4154112022140540a00d70141427811b8001f80"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "7415411a022140540a00d70145437811b8001f88"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨3,hex% "8415411a022140540a00d70145437811ba8015888415411a022140540a00d70145437811ba0017888415411a022140540a00d70145437811be000788"⟩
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
end Thomson18.Deletion.Images.Fall.S076.C020
