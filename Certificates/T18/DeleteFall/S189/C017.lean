import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 387281 through 387283 of forest segment 189 (3 roots,
walk cost 492). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S189.C017
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨13,hex% "1bfe6158312128150100d7028509540ad01409017000000000000000000000000000000000000000000000000013fe6158312128150100d7028509540a5014090171020a589c461e26785202a06d4c4ed02df0289481b02e3122fd526158312128150100d7028509540a501409015100000000000000000000000000000000000000000000000023fe6158310128150100d7028509540ad01409017000000000000000000000000000000000000000000000000023fe6158310128150100d7028509540a501409057000000000000000000000000000000000000000000000000023fe6148312128150100d7028509540a501409017100000000000000000000000000000000000000000000000023fe6148312128110500d7028509540a581409055000cb5200c2a43013cee88da41a0c40b20f538b1580474b5e44314158312128150500d702850d500a501409017100000000000000000000000000000000000000000000000023fe4158310128150500d702850d500ad0140901700000000000000000000000000000000000000000000000001bfe4158310128150500d702850d500a501409057100000000000000000000000000000000000000000000000023fe4158310128150500d702850d500a501409057000ae4ac6d0980a2411179d8221870605c87944a89da05a58c19b4158302128150500d702850d500a50140901710000000000000000000000000000000000000000000000001bfe2158312128150500d702850d500a50140901710"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "76158312128150500d702850d540ad0140901710"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "76158312128150500d702850d540a50140905710"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "66158312128150500d702850d540a58140905510"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 3 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S189.C017
