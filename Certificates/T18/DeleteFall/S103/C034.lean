import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 212358 through 212358 of forest segment 103 (1 roots,
walk cost 96). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S103.C034
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨3,hex% "a96b061301645220e79e22094647b9278184b8a1a062a1d00849d470a020140540a00e8a88aa3401138001f800000000000000000000000000000000000000000000000017fe49d450a020140540a00e8a88aa34011380017881ea0898e3c5104ac652180d5222c034d03a56220cae784f447e495470a020140540a00e8a88aa3401138001f80"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "649d470a020140540a00e8a88aa3409138001f88"⟩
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
end Thomson18.Deletion.Images.Fall.S103.C034
