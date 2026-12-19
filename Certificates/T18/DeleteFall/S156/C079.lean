import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 320900 through 320903 of forest segment 156 (3 roots,
walk cost 424). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S156.C079
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨3,hex% "1bfe49d4302122100540a8aa00eda80a50015505018000000000000000000000000000000000000000000000001bfe49d4302122100540a8aa00eda80a500135050181304122e63d67518611140d6c14c02d278bd06138a32047546649d4302122100540a8aa00eda80250015505018"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "749d4702122100540a8aa00eda80a50055500258649d4702122100540a8aa00eda80a52055100158"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "749d4702122100540a8aa00eda80a50017505018"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 3 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S156.C079
