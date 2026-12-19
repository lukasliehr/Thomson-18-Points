import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 173834 through 173834 of forest segment 84 (1 roots,
walk cost 94). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S084.C032
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨3,hex% "22b124ed731e68054028c8889d2b62a05701a81844f311fb84869d4302120140500a00e028caa154214a005780000000000000000000000000000000000000000000000001ffe69c4302120140500a00e8298aa154214a00578006b705e912810244ad61cc8321af20e0a6004129e2b726d9c8449d4302120140500a00e828caa154214a005780"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "669d4302120140500a00e829caa154214a005788"⟩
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
end Thomson18.Deletion.Images.Fall.S084.C032
