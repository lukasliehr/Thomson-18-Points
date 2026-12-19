import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 420533 through 421155 of forest segment 205 (8 roots,
walk cost 87). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S205.C002
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨0,hex% "0"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨8,hex% "841d050a82b1406b828a1b4025c0a881a02214408415050a82a1406b028a1b505408d701141551008415050a82a1406b828a1b505408d701510114108415070a92b1486b028a13405089501551001460869d450a021108601e8a381001bc0071aa04544074910502828108701e8a2950dc012035aa055600861d811a02a108401d702aa101a8d5015081170086150302928108701c701303d5072a0056810288"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def packets : List Packet := [data0]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  (single data0 hit0)

def current := packets.flatMap Packet.keys
theorem size : current.length = 8 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S205.C002
