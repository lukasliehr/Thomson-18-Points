import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 212942 through 212948 of forest segment 103 (3 roots,
walk cost 173). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S103.C087
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨4,hex% "16628ded430f11400a0a48e419a062a2412d30785c7194eec83691450a020140540a00e8a88aa2c8001780aa180000000000000000000000000000000000000000000000013fe499450a020140500a00e8a8caa2c8001780aa181071160c5b4ce0bc8902871034c853162246097142f38e4510f499450a020140500a00e8a8caa2c80017802a18047440865858068e29729e52b8233a56223e0c034d152029194499450a020140500a00e8a8caa288001790aa10"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "7699450a020140540a00e8a8caa2d80017803a18"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "6699450a020140540a00e8a8caa2c8001790aa18"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "8699450a020140540a00e8a8caa2d80035902a88"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 3 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S103.C087
