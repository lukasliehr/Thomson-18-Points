import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 94893 through 94924 of forest segment 46 (4 roots,
walk cost 222). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S046.C091
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨1,hex% "17fe7118112021100520a402854d052a940aa24aa00"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨3,hex% "77118112021108520a40a855d5522c04a8111e1087118112021108520a40a855d5522404a8115e1077118112021108520a40a855d5522504a8115610"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "67118112021100520a40a855d052ab40aa24aa10"⟩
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
end Thomson18.Deletion.Images.Fall.S046.C091
