import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 293734 through 293734 of forest segment 143 (1 roots,
walk cost 47). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S143.C021
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨4,hex% "23fe4914312022150540a00d2e8b400ac001e10058818a0a0806ac512bd3030cee410c05c5502b8233b4497b0758914914312022150140a00d2e8b400bc001e10078804a8212e1940122e267b0ed2bc6c008d06b82451d71426531a74914312022150140a00d2e8b400bc001e00078800a0a08c6ac512bd3030cee410c05b1502b8233b4497c69edb94914312022150140a00d2e8b400bc000e100788"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "74914312022150540a00dbe8b400bc001e100788"⟩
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
end Thomson18.Deletion.Images.Fall.S143.C021
