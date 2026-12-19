import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 268907 through 268934 of forest segment 131 (8 roots,
walk cost 156). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S131.C018
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨0,hex% "0"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨6,hex% "8495c312022150540a00c2a8d848b4005a1017888495c312022150540a00c2a8d848b40055100b988495c212022150540a00c228d848be01a8400f908495c212022150540a00c228d848bc01a8401f908495c212022150540a00c228d848bd01a84017908491c212022150540a00c2a8d848be05a0400f90"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨2,hex% "8495c312022150540a00c2a8d848bc000f9014188495c312022150540a00c2a8d848b4005c100f88"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 8 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S131.C018
