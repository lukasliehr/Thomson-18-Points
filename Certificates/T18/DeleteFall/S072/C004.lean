import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 147540 through 147632 of forest segment 72 (6 roots,
walk cost 604). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S072.C004
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨6,hex% "1bfe4150102322148560a40d3014142780155423c100ed586241950662a0e489e06942481de61a628531627016f0274150102322148560a40d3014142780154423c102025bda64a0a41c58a0b807345c2695e45a80c4a0f0185031ab4150102322148560a40d3014142780154403c100000000000000000000000000000000000000000000000023fe4150102322148560a40d3014142700154403c10000000000000000000000000000000000000000000000001bfe4150102322140560a40d7014142780155423c10000000000000000000000000000000000000000000000001bfe4150102322140560a40d7014142780154423c10"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "64150302322148540a40d7014142700155c27c10"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨2,hex% "84150302322148560a40d701414268015542bc1084150302322148540a40d7014142740155c25c10"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "74150302322148560a40d7014142780155423c10"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨2,hex% "7415410a023140560a40d70141427801aa823c3074150302322148560a40d7014142700155427c10"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append (single data3 hit3))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 6 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S072.C004
