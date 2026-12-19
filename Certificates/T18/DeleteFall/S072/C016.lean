import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 148125 through 148125 of forest segment 72 (1 roots,
walk cost 134). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S072.C016
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨6,hex% "1471b02e7a608590c02c44d1256c038f152205199e169311d854154312022148540a00d701414270003831558004a8ade10186c4b50e39205785a4321d03946a0093162db94d04154310022148540a00d70141427802382155800000000000000000000000000000000000000000000000023fe4154310022148540a00d70141427800383155800000000000000000000000000000000000000000000000023fe4154310022148540a00d70141427800382155800000000000000000000000000000000000000000000000017fe4154112122148540a00d70141427000383155800000000000000000000000000000000000000000000000023fe0154310022148540a00d7014142780238215580"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "64154312122148540a40d7014142780238315580"⟩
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
end Thomson18.Deletion.Images.Fall.S072.C016
