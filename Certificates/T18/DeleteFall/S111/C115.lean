import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 229365 through 229365 of forest segment 111 (1 roots,
walk cost 584). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S111.C115
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨7,hex% "13fe69d410a021140500200eaa8c820568055200b9008e53423481e581a275a18229d307046f58886445806aa11d4969d410a021140500200eaa8c820568055200b8020b410d16392f51c611140d6450a02e074bccd138a3206eb8c369d410a021140500200eaa8c820568055200a900000000000000000000000000000000000000000000000023fe69d410a021140500200e2a8c820568055200a900000000000000000000000000000000000000000000000023fe695410a021140500200eaa8c820568055200a9004c3ac81301a38a209729e5394234c1c2219eb035116289011868d410a021140500200eaa8c820568055200b900000000000000000000000000000000000000000000000023fe68d410a021140500200eaa8c820568055200a90"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "169d410a021140500a00eaa9c820d68055200b90"⟩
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
end Thomson18.Deletion.Images.Fall.S111.C115
