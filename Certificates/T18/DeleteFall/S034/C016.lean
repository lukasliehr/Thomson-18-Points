import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 71476 through 71476 of forest segment 34 (1 roots,
walk cost 21). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S034.C016
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨3,hex% "1496980b144a409de870e0c504a378191810ce4a04b3b6b4c88495410a222110540a80a0069c00dc007c201bc01495b8026422123da6414e34a8ce2adf180c2411c0c4377f5a7495410a202110540a80a0069c00dc007c201bc00825b8e84c4aa181ac805e650c2e291e85b1a04c4f0119771ab4954102222110540a80a0069c00dc007c201bc0"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "8495410a222110540a80a0069c00dc027c201fd0"⟩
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
end Thomson18.Deletion.Images.Fall.S034.C016
