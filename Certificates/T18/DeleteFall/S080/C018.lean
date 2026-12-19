import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 165816 through 165816 of forest segment 80 (1 roots,
walk cost 473). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S080.C018
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨4,hex% "17fe691c11a021140520a40e82942a254248080aa880000000000000000000000000000000000000000000000017fe691c11a021140520a40c82942a254248080aa88000000000000000000000000000000000000000000000001bfe691c11a021140500a40e82942a254258080aa880000000000000000000000000000000000000000000000017fe691c11a021100520a40e82942a254248080aa88"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "7691c11a021140520a40e82942a354258080aa88"⟩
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
end Thomson18.Deletion.Images.Fall.S080.C018
