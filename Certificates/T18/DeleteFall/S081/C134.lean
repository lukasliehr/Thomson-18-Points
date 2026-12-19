import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 167304 through 167304 of forest segment 81 (1 roots,
walk cost 182). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S081.C134
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨3,hex% "1a33260e4448b2b0270284f5340c8990272c8f3a60128d47010491411a221140500a00e82942a27c058500ab80166235f1640e91a8051202e629a072e264093023ce30967c066491411a221140500a00e82940a27c058500ab8002c4ac65302027a1c78a9a41a4e50c1c27988b601a88a8db82c491411a221140500200e82942a27c058500ab80"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "7491411a221140500a00e82942a37c058500ab88"⟩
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
end Thomson18.Deletion.Images.Fall.S081.C134
