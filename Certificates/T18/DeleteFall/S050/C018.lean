import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 103147 through 103148 of forest segment 50 (2 roots,
walk cost 638). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S050.C018
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨6,hex% "13fe5118112021108520ac0a85495532044f0003e0010958226705e280d443b0ad69d2b009e58446c090c853a794b05118112021008520ac0a85495532044f0003e00000000000000000000000000000000000000000000000001bfe5118112021008520ac0a85495132054f0013e000000000000000000000000000000000000000000000000023fe5118112021008520ac0285495532044f0013e000ac73c480242a32db021e23091cf2c0c85304788c0d4aed45445118110021108520ac0a85495532044f0003e000000000000000000000000000000000000000000000000023fe5118110021108520ac0285495532044f0013e00"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "15118112021108520ac0a85495532054f0013e08"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "85118112021108520ac0a85495532054e0017e08"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 2 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S050.C018
