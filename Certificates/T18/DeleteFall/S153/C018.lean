import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 313801 through 313820 of forest segment 153 (8 roots,
walk cost 529). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S153.C018
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨3,hex% "17fe491c10a021108540a8aa00e4aa37004aa0107400000000000000000000000000000000000000000000000017fe491c10a021108540a8aa00e4aa37004aa0105401a22bd0471e2380161628c949dcb88ca2035417b110219d246c491c10a021108540a8aa00e4aa37004aa000740"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "6491c10a021108540a8aa00e4aa37045aa010740"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨7,hex% "8495c30a020100540a8aa00e4aa370413d000b487495c30a021100540a8aa00e4aa370412e0007487495c30a021100540a8aa00e4aa370412c000f488495c30a021100540a8aa00e4aa370412d000b488495c30a021100540a88200e4aa370412f402ac08495c30a020100540a8aa00e4aa370402b4135088495c30a020100540a8aa00e4aa370402a413548"⟩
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
end Thomson18.Deletion.Images.Fall.S153.C018
