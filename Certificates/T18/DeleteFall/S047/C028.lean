import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 97482 through 97482 of forest segment 47 (1 roots,
walk cost 162). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S047.C028
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨6,hex% "1ffe5958112020100520a40a855c1522a81aa84a8000000000000000000000000000000000000000000000000013fe5958112020100520a40a855c1522a80aa84a800000000000000000000000000000000000000000000000001ffe5958112020100520a40a85589522a81aa84a800000000000000000000000000000000000000000000000001ffe5948112020100520a40a85589522a81aa84a800000000000000000000000000000000000000000000000001ffe5858112020100520a40a855c1522a81aa84a8001511248c3b46e03c30594c8810c853071701611352f29d1e6655858112020100520a40a855c1522a80aa84a800"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "85958112020100520a40a855c952aa81aa84a820"⟩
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
end Thomson18.Deletion.Images.Fall.S047.C028
