import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 39197 through 39211 of forest segment 19 (7 roots,
walk cost 486). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S019.C018
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨2,hex% "23fe695c108020110500a8020074aa25501ba0017c00000000000000000000000000000000000000000000000023fe695c102020110500a8020074aa25501ba0017c0"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "7695c10a020110500a80a0074aa35501be0007c8"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "1695c10a020110500a80a0074aa35501ba0017c8"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨5,hex% "8695c302020110500ac0a0074aa355012a8155c08695c302020110500a80a0074aa355012a8155c88695c30a020110500a80a0074aa355012a8115c88695c30a021110500a80a0074aa355002a8125c88695c10a020110500a80a0074aa35501ba8015c8"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 7 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S019.C018
