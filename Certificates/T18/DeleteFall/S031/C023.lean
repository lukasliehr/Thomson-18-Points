import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 65115 through 65196 of forest segment 31 (6 roots,
walk cost 127). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S031.C023
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨3,hex% "16708d4c445253400f7104d518830322d4ae07409c1794014924954302320110140a80a0069f002f021d0007d000000000000000000000000000000000000000010168202a3ff4954302120110540a80a0069d002f025d0007d000000000000000000000000000000000000000010168202a3ff4954302120110540a80a0069d002f025d0007c0"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨6,hex% "84954302320118540a80a0068a8003e15616ad2084954302320118540a80a006cba003e15614a82084954302320110540a80a0069d00af025d2007d064954302320110540a80a0069f00af021d2007d084954302320110540a80a0069f00ad021d2017d084954302320110540a80a0069c00af027d2007d0"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def packets : List Packet := [data0]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  (single data0 hit0)

def current := packets.flatMap Packet.keys
theorem size : current.length = 6 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S031.C023
