import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 245243 through 245243 of forest segment 119 (1 roots,
walk cost 423). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S119.C182
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨12,hex% "23fe69d4302122140540a00eaa08a8003c058100a180000000000000000000000000000000000000000000000023fe69d4302122140500a00eaa0ca8003c058100a180000000000000000000000000000000000000000000000023fe69d4302122140500a00e2a0ca8003c058100a180000000000000000000000000000000000000000000000023fe6954302122140540a00eaa0ca8009c058100a180000000000000000000000000000000000000000000000017fe49d4302122140540a00eaa8ca8003c058100a1812a230e008ca85ba0d79a2209466238f08a1a24bd405b07cc6549d4302122140540a00eaa0ca8009c158100a180000000000000000000000000000000000000000000000023fe49d4302122140540a00eaa0ca8009c058100a1812f530232096881e26715a029e030b92f8a0c412d8a6803243c49d4302122140540a00eaa0ca8003c158100a180000000000000000000000000000000000000000000000023fe49d4302122140540a00eaa0ca8003c058100a180000000000000000000000000000000000000000000000023fe49d4302122140500a00eaa0ca8003c058100a180000000000000000000000000000000000000000000000023fe09d4302122140540a00eaa0ca8009c058100a180000000000000000000000000000000000000000000000023fe09d4302122140540a00eaa0ca8003c058100a18"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "669d4302122140540a00eaa8ca800bc158100a18"⟩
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
end Thomson18.Deletion.Images.Fall.S119.C182
