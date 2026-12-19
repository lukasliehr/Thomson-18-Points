import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 239476 through 239476 of forest segment 116 (1 roots,
walk cost 130). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S116.C232
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨4,hex% "1bfe6954302020140540a00eaa8ca8017c17402052018a2b461301648a60879dc239461745303104b7a1a062bf5c7b6954302020140540a00eaa8ca8015c154120520000000000000000000000000000000000000000000000001bfe49d4302020140540a00eaa8ca8017c17402052018a2b461301648a60879dc239461745303104b7a1a06297844349d4302020140540a00eaa8ca8015c154120520"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "769d4302020140540a00eaa8ca8017c174120520"⟩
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
end Thomson18.Deletion.Images.Fall.S116.C232
