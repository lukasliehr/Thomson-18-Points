import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 213219 through 213220 of forest segment 104 (2 roots,
walk cost 241). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S104.C048
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨6,hex% "262c467709a06120a5a5e87142b49c6410190799aa8a2a8c7b69d450a020140540a00e8a88aa0cc0007900a1820a485ab344af2380819c4c54506681907904b49c61714c341969d450a020140540a00e8a88aa09c0007900a180000000000000000000000000000000000000000000000017fe69d450a020140540a00e8a88aa05c0007900a180000000000000000000000000000000000000000000000023fe69d450a020140540a00e0a88aa09c0007900a180000000000000000000000000000000000000000000000023fe69d450a020140540a00e0a88aa05c0007900a180000000000000000000000000000000000000000000000023fe69d410a020140540a00e8a88aa05c0007900a18"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "769d450a020140540a00e8a8caa0d80038101f88"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "669d450a020140540a00e8a8caa0de0007900a18"⟩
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
end Thomson18.Deletion.Images.Fall.S104.C048
