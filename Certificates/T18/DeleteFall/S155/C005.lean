import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 317448 through 317454 of forest segment 155 (6 roots,
walk cost 271). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S155.C005
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨2,hex% "687053023c11130e56acca4314f198406c0a122e27726b8c1c49d4702120100540a8aa00e9aa025205010154817151a08725a460ca201c2f8340b49e2f5304e2a0c408ea741849d4702120100540a8aa00e9aa0250015505018"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨4,hex% "749d4702120100540a8aa00edaa0a50055404258849d4702120100540a8aa00edaa0a50055500258849d4702120100540a8aa00edaa0a50055004358849d4702120100540a8aa00edaa0a52055004158"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "649d4702120100540a8aa00edaa0a52050501548"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "749d4702120100540a8aa00edaa0a50017505018"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 6 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S155.C005
