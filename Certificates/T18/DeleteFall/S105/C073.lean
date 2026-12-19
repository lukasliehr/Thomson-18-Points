import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 215515 through 215516 of forest segment 105 (2 roots,
walk cost 601). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S105.C073
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨5,hex% "13fe49d4702020140540a00e8a89a803542852015900000000000000000000000000000000000000000000000017fe49d4702020140540a00e8a89a803542842015900eb13881301836a511829e520c2e3a6023162b0350f629ab88249d4702020140540a00e8a89a8035408520159002b3b120208a8339af8aa03184862ba026a1e74ac0a8b30d82649d4702020140540a00e8a89a80350285201590000000000000000000000000000000000000000000000001ffe49d4702020140540a00e8a89a80350085201590"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "749d4702020140540a00e8a89a80b40285205f90"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "649d4702020140540a00e8a89a80bd4285201590"⟩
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
end Thomson18.Deletion.Images.Fall.S105.C073
