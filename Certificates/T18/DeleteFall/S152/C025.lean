import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 313215 through 313233 of forest segment 152 (6 roots,
walk cost 496). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S152.C025
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨5,hex% "cb189af430f10c00a2a48e419806aa0412d31185ee396e582649d450a020100540a8aa00e0aa360112a00174810969803088ea7adcc8162408ce5790c88452e1018a5b46090949d450a020100540a8aa00e0aa360112a00170814b10ded441312300629c2e429a061a114ac4419dcf0978693449d450a020100540a8aa00e0aa360112a00154808573c024854659e0d62223095cf20ce9588c88440c53614d8d49d450a020100540a8aa00a0aa360112a0017480000000000000000000000000000000000000000000000023fe495450a020100540a8aa00a0aa360112a001748"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "849d450a020100540a8aa00e0aa36091b8001f48"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "649d450a020100540a8aa00e0aa36091ba001748"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨4,hex% "749d0708021100540a8aa00e0aa360912f455020749d4702020100540a8aa00e0aa360902f417408849d470a020100540a8aa00e0aa360902f413408749d4702020100540a8aa00e0aa360912a415548"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 6 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S152.C025
