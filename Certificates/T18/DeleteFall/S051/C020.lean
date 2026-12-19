import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 104554 through 104554 of forest segment 51 (1 roots,
walk cost 377). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S051.C020
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨6,hex% "13fe5958312020100500a40a854c850aa802a84aa000000000000000000000000000000000000000000000000023fe5958312020100500a40a854c050aa802a84aa20000000000000000000000000000000000000000000000001bfe4958312020100520ac0a8548852aa802a84aa200000000000000000000000000000000000000000000000023fe4958312020100520ac0a8548850aa802a84aa20000000000000000000000000000000000000000000000001bfe4958312020100520ac02854c852aa802a84aa00000000000000000000000000000000000000000000000001bfe4958312020100520ac028548852aa802a84aa20"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "15958312020100520ac0a854c852aa812a84aa20"⟩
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
end Thomson18.Deletion.Images.Fall.S051.C020
