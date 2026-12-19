import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 173816 through 173816 of forest segment 84 (1 roots,
walk cost 357). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S084.C023
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨4,hex% "23fe699430a021140500a00e828c02154210f8454200657262b5308d018470bd106804f4298b704868262519ca28a049d430a020140500a00e828c0215421278455200000000000000000000000000000000000000000000000023fe49d410a021140500a00e828c02154212b845520000000000000000000000000000000000000000000000001bfe499430a020140500a00e829c02154210f845520"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "569d430a021140500a00e829c02154212f845520"⟩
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
end Thomson18.Deletion.Images.Fall.S084.C023
