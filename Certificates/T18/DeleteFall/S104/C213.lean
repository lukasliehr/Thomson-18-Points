import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 214832 through 214833 of forest segment 104 (2 roots,
walk cost 94). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S104.C213
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨4,hex% "23fe499450a021140540a00e8a89aa0c0c02a100298000000000000000000000000000000000000000000000001bfe489450a021140540a00e8a89aa242c0aa8080980000000000000000000000000000000000000000000000023fe489450a021140540a00a8a89aa2c0c0aa8080980000000000000000000000000000000000000000000000023fe489450a021140540a00a8a89aa242c0aa808098"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "7499450a021140540a00e8a8daa2c2c0aa8080986499450a021140540a00e8a8daa2c2c0aa100298"⟩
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
end Thomson18.Deletion.Images.Fall.S104.C213
