import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 242537 through 242553 of forest segment 118 (6 roots,
walk cost 224). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S118.C068
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨4,hex% "1ffe499410a023140540200eaa80a836214ad000b80000000000000000000000000000000000000000000000001ffe499410a023140540200eaa80a836211ad000b801ea49d8e03482444c582c2330e2c5345079dc5224080ac781bd499410a023140540200eaa80a826214ad000b80000000000000000000000000000000000000000000000001bfe499410a023140540200e2a80a836214ad000b80"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨4,hex% "8499410a023140560a40ea080a836215aa80aa407499410a023140560a40ea280a836215aa80a8407499410a023140540a00eaa80a836215aa0107888499410a023148540a00eaa80a836215aa010780"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨2,hex% "8499410a023140540a00eaa80a836215ad000b888499410a023140540a00eaa80a836215ac000f88"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 6 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S118.C068
