import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 95407 through 95414 of forest segment 46 (5 roots,
walk cost 130). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S046.C122
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨6,hex% "1a25c0c53b1037ba20205492b8e68a9e10256d60d101131a889711c11a021100520a00a855c012c144aa80aa10160505c978a236918581cc848d6d3962f600412190a743ba848711c11a021100520a00a855c012c144aa20aa1018f2b866134112412b0a14741a0e544812880c79dab1a4a183a711811a021100520a40a855c012e104aa20aa100000000000000000000000000000000000000000000000023fe511c11a021100520a00a855c012e144aa20aa000000000000000000000000000000000000000000000000023fe511c11a021100520a00a855c012a144aa20aa100000000000000000000000000000000000000000000000023fe311c11a021100520a00a855c012a144aa20aa10"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨5,hex% "8711c11a021100520a40a855d012f540aa0082a88711c11a021100520a40a855c012f54482a0aa086711c11a021100520a40a855c012e044aaa0aa906711c11a021100520a40a855c012e144aaa0aa108711c11a021100520a40a855c012a144aaa4aa10"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def packets : List Packet := [data0]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  (single data0 hit0)

def current := packets.flatMap Packet.keys
theorem size : current.length = 5 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S046.C122
