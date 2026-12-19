import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 402394 through 402403 of forest segment 196 (4 roots,
walk cost 143). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S196.C013
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨2,hex% "1b1404822acca3a5d060de08102588d4833ce95b44c7025b40b4910502020108420e8528a900ba7845aa0555001eb2a061824ea311cc881a21ae250920853927799a0609ca0524910502020108420e8528a900ba7845aa045500"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨4,hex% "8491450a021108420e8528a900fa7805aa02309064910502020108420e8528a900fb7845aa05550074910502021108420e8528a900fb7845aa05540074910502121108420e8528a900fb7845a8055400"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def packets : List Packet := [data0]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  (single data0 hit0)

def current := packets.flatMap Packet.keys
theorem size : current.length = 4 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S196.C013
