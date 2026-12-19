import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 154834 through 154837 of forest segment 75 (3 roots,
walk cost 110). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S075.C112
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨3,hex% "1ffe41d470a023140540a00d70145426a002e00038816a2b50f8b060824e1208ce59d8072a30334a178d22220df48841d450a023140540200d70145426a012c000f88000000000000000000000000000000000000000000000001ffe41d450a023140540200d70105436a012c000f88"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨3,hex% "841d4702022140540a00d70145436a003f817008841d470a023140540a00d70145436a012e000788841d470a023140540a00d70145436a012c000f88"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def packets : List Packet := [data0]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  (single data0 hit0)

def current := packets.flatMap Packet.keys
theorem size : current.length = 3 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S075.C112
