import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 193493 through 193493 of forest segment 94 (1 roots,
walk cost 150). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S094.C056
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨4,hex% "13fe695430a023140540200e8288a8154202b8025080000000000000000000000000000000000000000000000023fe695430a023140540200e028ca8154202b8025081233b024501628222e799a529c640b92b899e2032086a82f84d695430a023140500a00e828ca8254202b8025080000000000000000000000000000000000000000000000023fe695430a003140500a00e828ca8254202b802508"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "6695430a023140540a00e828ca8354202b812508"⟩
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
end Thomson18.Deletion.Images.Fall.S094.C056
