import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 182647 through 182653 of forest segment 89 (2 roots,
walk cost 453). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S089.C042
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨4,hex% "17fe6958302120140540a00e0284aa354214a8055800418a9801952d438ef32e04784864344e49ca350171830849326958302120140540a00e0284aa35421428055800000000000000000000000000000000000000000000000017fe6958302120140540a00a0284aa354214a8055802051b8ea6ae26789200a08c4c4ee5814c289a8805e6191bd53d2958302120140540a00e8284aa3542142805580"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "8695c30a120140540a00e8284aa354200f811c08"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "6695c302120140540a00e8284aa354214a805588"⟩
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
end Thomson18.Deletion.Images.Fall.S089.C042
