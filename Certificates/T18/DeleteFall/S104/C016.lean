import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 213069 through 213069 of forest segment 104 (1 roots,
walk cost 153). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S104.C016
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨3,hex% "10578d8a4b8910404b09ccd419ea0348c5c441825c519f8dcb7299410a021140540a00e8a8ca805541858205200e95098e6bd101ac05218310214c5b4cf8262220cee09442d53299410a021140540a00e8a8ca805541819205200000000000000000000000000000000000000000000000023fe09d450a021140540a00e8a8ca80154181920520"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "669d450a021140540a00e8a8ca80554185920520"⟩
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
end Thomson18.Deletion.Images.Fall.S104.C016
