import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 176366 through 176372 of forest segment 86 (3 roots,
walk cost 642). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S086.C041
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨4,hex% "17fe49d470a220140500a00e829d0008dc4540405280000000000000000000000000000000000000000000000023fe49d470a220140500a00e82950008dc4540405280000000000000000000000000000000000000000000000023fe49d470a220140500a00e829500087c4540405280000000000000000000000000000000000000000000000023fe49d470a220140500a00e829402087c454048428"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "649d470a220140500a00e82950a09fc454048428"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "649d470a220140500a00e82950209fc454048528"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "649d470a220140500a00e829d0209fc454040528"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 3 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S086.C041
