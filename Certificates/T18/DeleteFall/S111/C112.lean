import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 229360 through 229360 of forest segment 111 (1 roots,
walk cost 220). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S111.C112
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨3,hex% "17fe68d410a021140500a00eaa9c0205704542007900e970ca11190d8322b7914029c6f418818262a689cb602b155d68d410a021140500a00eaa9c020570454200390140485ab344b023c6e41c4c520c46819178c4b49ca17428a56c68d410a021140500a00eaa8c020570454200790"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "769d410a021140500a00eaa9c020d70455200790"⟩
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
end Thomson18.Deletion.Images.Fall.S111.C112
