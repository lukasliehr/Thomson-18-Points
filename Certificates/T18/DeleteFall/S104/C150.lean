import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 214557 through 214574 of forest segment 104 (7 roots,
walk cost 118). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S104.C150
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨0,hex% "0"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨7,hex% "8489450a021140560a40e8a850a2d544c03054288489450a021140560a40e8a850a2d544c010d4288499450a021148560a40e8a89a02d502850094288499450a021148560a40e8a89a02d502852014288499450a021148560a40e8a88a82d504842285088499450a021148560a40e8a88a82d502852480288499450a021148560a40e8a89a02d50205029428"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def packets : List Packet := [data0]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  (single data0 hit0)

def current := packets.flatMap Packet.keys
theorem size : current.length = 7 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S104.C150
