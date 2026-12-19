import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 245891 through 245899 of forest segment 120 (5 roots,
walk cost 533). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S120.C018
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨9,hex% "17fe499410a023140540200eaa8ca82d6000d000b880000000000000000000000000000000000000000000000017fe499410a023140540200eaa89a80d6000d100b8818b5244f1b4803c4d04142e311805460f70ce51256d0a374dc0499410a023140540200e2a8ca8256000d100b880000000000000000000000000000000000000000000000023fe499410a023140540200e2a8ca82560005100b881074a9ee62c86040411c4ad119ac02d4e7c6080a46521fe19a0499410a023140540200e2a89a8256000d100b880022a1eb53023340e44c5cd119a10298b1b8a7791104c72ddba499410a023140540200e2a89a80d6000d100b880000000000000000000000000000000000000000000000013fe499410a021140540a00eaa8ca82d6000d000b880000000000000000000000000000000000000000000000017fe499410a021140540a00eaa8ca82560009100b880000000000000000000000000000000000000000000000023fe099410a023140540200eaa8ca82d6000d000b88"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨4,hex% "8499410a023140540a00eaa8da82c2000f80ac188499410a023140140a00ea88da82d6000f902a487499410a023140540a00eaa8da82c2000790aa187499410a023140540a00eaa8da82d20007802e18"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "6499410a023140540a00eaa8da82d6000d100b88"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 5 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S120.C018
