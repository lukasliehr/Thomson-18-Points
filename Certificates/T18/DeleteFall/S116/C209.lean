import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 239304 through 239307 of forest segment 116 (4 roots,
walk cost 719). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S116.C209
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨4,hex% "30c16942844395e6731b1038a3089aa62ce4322097c56355169d410a020140500a00e2a8ca205e000f800c180c162900208a75b60e8a5e31942433cee135114ac0a832ca47b695410a020140540a00eaa8ca20d6000f800c18000000000000000000000000000000000000000000000001ffe695410a020140540200eaa88aa0d6000f800c18000000000000000000000000000000000000000000000001ffe695410a020140540200eaa88aa05e000f800c18"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "669d410a020140540a00eaa8caa0dc000b801d18"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨2,hex% "769d410a020140540200eaa8ca20de000f901528769d410a020140540a00eaa8caa0de0007900a18"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "669d410a020140540a00eaa8caa0de000f800c18"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 4 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S116.C209
