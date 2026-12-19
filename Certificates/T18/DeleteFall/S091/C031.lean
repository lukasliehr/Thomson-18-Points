import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 186766 through 186787 of forest segment 91 (4 roots,
walk cost 84). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S091.C031
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨2,hex% "1ffe49d4502221140540a00e8289aa05541059154000c5511821b52e3c10f0ae20098885344f494f18396c182e708a49d4502221140540200e8289aa0554105915400"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨4,hex% "849d4502221140540a00e828daa0554185915400849d450a220140540a00e828daa05541859114088499450a221140540a00e828daa2c2c0aa8080986499450a221140540a00e828daa2d2c02a802098"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def packets : List Packet := [data0]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  (single data0 hit0)

def current := packets.flatMap Packet.keys
theorem size : current.length = 4 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S091.C031
