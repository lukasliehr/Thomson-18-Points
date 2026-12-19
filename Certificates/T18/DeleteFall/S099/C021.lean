import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 203499 through 203500 of forest segment 99 (2 roots,
walk cost 186). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S099.C021
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨7,hex% "1ffe691c11a021140520a00e0a842a75021a8000b88000000000000000000000000000000000000000000000001ffe691c11a021140520a00c0a942a75021a8000b880e8612260b40e1bd5012d25690c853c450c22c038e35a7c20c6691c11a021140520a00c0a942a65021a8000b880000000000000000000000000000000000000000000000013fe291c11a021140520a00e0a942a75021a8000b8816a41c05311a370a2963e012844748e3023dcb6290603524998291c11a021140520a00e0a942a75001a8000b88109605a71380f24171195462190a6bca18458011c6b72422d9a291c11a021140520a00e0a942875021a8000b881e72a9904452e1b4061102b532283340e4ae04788e3097cccc6291c11a021140520a00c0a942a75021a8000b88"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "8695c11a021140520a00e0a942a75021a1002b88"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "8695c11a021140520a00e0a942a75021a9000b88"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 2 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S099.C021
