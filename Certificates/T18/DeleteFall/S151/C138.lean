import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 310488 through 310515 of forest segment 151 (8 roots,
walk cost 200). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S151.C138
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨0,hex% "0"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨7,hex% "8491450a120108500a8aa00f46a2d4011744f0208491450a120108500a8aa40f54a2d4011544d42084914502120100500a8aa00f5422d4015f44d52084914502120100500a8aa00f54a2d4015f44d42084914502120108500a8aa00fdc22d4015740552074914502120108500a8aa00fd422d4015744552084914502120108500a8aa00fd4a2d40157445420"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "8491450a120108500a8aa00f44a2d4011744f420"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 8 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S151.C138
