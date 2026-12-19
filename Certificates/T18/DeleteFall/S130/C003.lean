import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 266624 through 266624 of forest segment 130 (1 roots,
walk cost 173). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S130.C003
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨4,hex% "1ae3148f8a98940ce012c30581908a44a41caf734c3093a0c57495430a122150540a00c2a8d00b2a1007801c080000000000000000000000000000000000000000000000023fe495430a122150540a00c2a8d00b281007801c081a77a4a21850672e2a61200285e788cc4726086896c50337048495430a122150540a00c2a8d00a2a100f801c080000000000000000000000000000000000000000000000023fe495430a122150540a00c2a0904b281007801c08"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "7495430a122150540a00c2a8d04b2a100f811c08"⟩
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
end Thomson18.Deletion.Images.Fall.S130.C003
