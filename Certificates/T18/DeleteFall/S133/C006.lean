import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 272649 through 272650 of forest segment 133 (2 roots,
walk cost 123). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S133.C006
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨2,hex% "150311116396f1a40511c2d6410a02d313344f238e30970055b491411a022050540a00c8a89a0aca002f80a410123531a2018875a22e815e128c246b8ef8990a1260c02f58517491410a022150540a00c2a8ca0aca002f80a410"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "7491411a022150540a00caa8da0ada0025102b887491411a022150540a00caa8da0aca002f80a418"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def packets : List Packet := [data0]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  (single data0 hit0)

def current := packets.flatMap Packet.keys
theorem size : current.length = 2 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S133.C006
