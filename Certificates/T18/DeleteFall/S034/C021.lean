import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 71557 through 71557 of forest segment 34 (1 roots,
walk cost 42). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S034.C021
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨12,hex% "703e820427ff495430a222110540a80a0069e009e003c200fc008258ce84c4aa601b0705e65102329de85b1a04c5d0118c1c16495430a222110540a80a0069e009e003c200bd012b7a8e66c5cc2141018448511e95a20e881ac31c611141bc8d495430a222110540a80a0069e001e003c200bd0000000000000000000000000000000000000000703e820427ff495430a222010540a80a0069e009e003c200fc002b138c84c4aa601b0191e75102e29e085b00d4886f898c1c16495430a220110540a80a0069e009e023c200fc002f58d066c5cc2141052447512095a1e31340c31dc18941bc8d495430a220110540a80a0069e009e023c000fc0000000000000000000000000000000000000000703e820427ff495430a202110540a80a0069e009e003c200fc014909c025c490619e8695c3520a119d71811c61240c7b729c93495430a202110540a80a0069e009e003c200bd012b7a8e66c5cc2141018448511e95a20e881ac31c61116c65ae495430a202110540a80a0069e001e003c200bd0000000000000000000000000000000000000000703e820427ff495430a202010540a80a0069e009e003c200fc00a14b4625c490619e83a9c0520a171d62790668a5ac80329c93495430a200110540a80a0069e009e023c200fc002f58d066c5cc2141052447512095a1e31340c31dc1896c65ae495430a200110540a80a0069e009e023c000fc0"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "8495430a222110540a80a0069e009e023c200fd0"⟩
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
end Thomson18.Deletion.Images.Fall.S034.C021
