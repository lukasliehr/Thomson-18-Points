import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 146901 through 146924 of forest segment 71 (3 roots,
walk cost 205). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S071.C017
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨12,hex% "282e820327ff415470a223140540a00d70141427a000a802588000000000000000000000000000000000000000282e820327ff415470a223140540200d70141427a000a802588000000000000000000000000000000000000000282e820327ff415470a203140540a00d70141427a002a802588000000000000000000000000000000000000000282e820327ff415470a203140540200d70141427a002a802588000000000000000000000000000000000000000282e820327ff415470a023140540a00d70141427a000a802588000000000000000000000000000000000000000282e820327ff415460a223140540a00d70141427a002a802588000000000000000000000000000000000000000282e820327ff415460a223140540a00d70141427a000a802588000000000000000000000000000000000000000282e820327ff415460a223140540200d70141427a002a802588000000000000000000000000000000000000000282e820327ff415460a203140540a00d70141427a002a80258816a40225310e3625af809c168c8129e3033d2b62902038db087415410a222140540a00d70141437801b8000f88000000000000000000000000000000000000000000000001ffe411470a223140540a00d70141427a002a810588000000000000000000000000000000000000000000000001ffe411470a203140540a00d70141427a002a812588"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "7415450a222140540a00d70141437a01ba0017887415450a222140540a00d70141437a01b8001f88"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "8415470a223140540a00d70141437a002a812588"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 3 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S071.C017
