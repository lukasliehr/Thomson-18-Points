import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 146898 through 146899 of forest segment 71 (2 roots,
walk cost 46). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S071.C015
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨5,hex% "13153c0659c302904c1b9a8821c20916f8814c398654b651c89415450a222140540a00d70141427a01b00037800c25456809d2500dcc691f070025191af4b151408d059ffe48f415450a222140540a00d70141427a01ad000b8010a2c447219815b86d025f070026224f01458a7acad40d1e08b415450a222140540a00d70141427a00bd000b8010a2c447219815b86d025f070026224f01458a7acad40ebfda8415450a222140500a00d70141427a00bd000b800e50b80b3350f226021aa2c0950e501823262b81c647b64c59f415440a222140540a00d70141427a01b0003780"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "8415450a222140540a00d70141437a01bd000b887415450a222140540a00d70141437a01b0003f88"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def packets : List Packet := [data0]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  (single data0 hit0)

def current := packets.flatMap Packet.keys
theorem size : current.length = 2 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S071.C015
