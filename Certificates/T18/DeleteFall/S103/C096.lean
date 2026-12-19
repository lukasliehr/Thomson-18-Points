import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 212979 through 212979 of forest segment 103 (1 roots,
walk cost 146). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S103.C096
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨7,hex% "1ffe699450a020140540a00e0a8ca82ca008510ab80000000000000000000000000000000000000000000000001ffe699450a020140440a00e8a88aa2ca008510ab801914246f23600389613154e82580544a173ce312da6222e148e499450a020140540a00e8a8ca82ca008510ab800000000000000000000000000000000000000000000000017fe499450a020140540a00e8a8ca82ca0085108b88000000000000000000000000000000000000000000000001ffe299450a020140540a00e8a8ca82ca008510ab80000000000000000000000000000000000000000000000001ffe299450a020140540a00e8a8ca82ca0085108b88122195e80c011239aa61967429a628c248b00271df05a7a015a099450a020140540a00e8a8ca82ca0085108b88"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "8699450a020140540a00e8a8caa2ca008510ab88"⟩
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
end Thomson18.Deletion.Images.Fall.S103.C096
