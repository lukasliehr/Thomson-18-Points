import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 185100 through 185100 of forest segment 90 (1 roots,
walk cost 170). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S090.C072
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨4,hex% "17fe69d410a020140440a00e8288aa15421b5002b800000000000000000000000000000000000000000000000023fe69d410a020140440a00e8288aa15420b5002b800000000000000000000000000000000000000000000000023fe699410a020140440a00e8288aa15421b5002b800000000000000000000000000000000000000000000000023fe68d410a020140440a00e8288aa15421b5002b80"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "769d410a020140540a00e828caa15421b5002b88"⟩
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
end Thomson18.Deletion.Images.Fall.S090.C072
