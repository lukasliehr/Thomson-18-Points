import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 241389 through 241474 of forest segment 117 (12 roots,
walk cost 127). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S117.C139
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨0,hex% "0"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨12,hex% "849d410a020140540a00eaa8daa0d8002f803418749d410a020140540a00eaa8daa0da002f802418849d410a020140540a00eaa89a80de0285200f90849d410a020140540a00eaa8da80dc0205201f90849d410a020140540a00eaa8da80de0205200f90849d410a020140540a00ea88daa0da002a402f90849d410a020140540a00eaa8daa09a01a0102f90849d410a021140540a00eaa8daa0d6000e100788849d410a021140540a00eaa8daa0d2000f902818749d410a021140540a00eaa89a00d60295200f90849d410a021140540a00eaa89a00d28295202b90849d410a021140540a00eaa88a80d70685200790"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def packets : List Packet := [data0]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  (single data0 hit0)

def current := packets.flatMap Packet.keys
theorem size : current.length = 12 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S117.C139
