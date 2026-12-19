import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 187277 through 187284 of forest segment 91 (3 roots,
walk cost 94). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S091.C076
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨3,hex% "1ffe49d4702220140500a00e828caa03e0160100f800000000000000000000000000000000000000000000000017fe49d4302220140540a00e828da803e0160100f80000000000000000000000000000000000000000000000001ffe4954702220140540a00e828da803e0160100f80"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨3,hex% "849d4702220140540a00e828d8a0be0054200f90849d4702220140540a00e828daa03e0160100f90849d4702220140540a00e828daa03c0160101f90"⟩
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
end Thomson18.Deletion.Images.Fall.S091.C076
