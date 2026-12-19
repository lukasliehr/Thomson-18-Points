import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 239519 through 239519 of forest segment 116 (1 roots,
walk cost 306). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S116.C251
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨2,hex% "2233c8940ce07162c6ae0a285c71904062d2f335508a01201a69d410a021140540200eaa88aa096000f800c18062238c8485407960c5b627094ee110695b00d33e305208dd0b699430a021140540200ea888aa096000f800c18"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "769d430a021140540a00eaa8caa096000f800c18"⟩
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
end Thomson18.Deletion.Images.Fall.S116.C251
