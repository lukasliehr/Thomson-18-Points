import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 154146 through 154154 of forest segment 75 (4 roots,
walk cost 224). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S075.C082
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨4,hex% "1ffe41d460a020140540a00d701454268010f8295100000000000000000000000000000000000000000000000017fe415470a020140540a00d701454268010f82951010b801ca49185885a7309e33bc2d2a60c5c4834280233a758c14154702021140540a00d701454268010f8294101e28158348101719ab3aa240be272b4825a4667019042b22c73415450a120140540a00d701454268010f829510"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "841d470a121140540a00d701454268010f829510841d4702120140540a00d70145436a810f815408"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨2,hex% "741d4702120140540a00d70145436a801f815808841d470a121140540a00d70145436a810e000788"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 4 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S075.C082
