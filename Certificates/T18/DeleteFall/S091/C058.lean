import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 187082 through 187082 of forest segment 91 (1 roots,
walk cost 280). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S091.C058
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨5,hex% "17fe49d4702220140440a40e8289a801541550085200000000000000000000000000000000000000000000000017fe49d4502220140540a40e8289a809541548085200000000000000000000000000000000000000000000000023fe49d4502220140540a40e8289a809501548085200000000000000000000000000000000000000000000000017fe49d4502220140540a40a8289a809541558085200000000000000000000000000000000000000000000000023fe49d4502220140540840e8289a80954154808520"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "649d4702220140540a40e8289a80954155828520"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def packets : List Packet := [data0]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  (single data0 hit0)

def current := packets.flatMap Packet.keys
theorem size : current.length = 1 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S091.C058
