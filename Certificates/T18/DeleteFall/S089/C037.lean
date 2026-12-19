import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 182623 through 182629 of forest segment 89 (5 roots,
walk cost 1018). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S089.C037
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨9,hex% "1bfe695430a021140540a00e8284aa354202c000b88068628c0209277b61171561214e333c2e4c10d12e2a033e54f8695430a021140540a00e8284aa350202c000b880000000000000000000000000000000000000000000000023fe695430a021140540200e8284aa350202c000f880000000000000000000000000000000000000000000000023fe695430a021140540200e0284aa350202c000f880000000000000000000000000000000000000000000000023fe695430a021140500200e8284aa350202c000f88000000000000000000000000000000000000000000000001bfe495c30a021140540a00e8284aa350202c000f88068628c0209277b57171601204e333cae4c10d12e2a033e74f8495c30a021140540a00e8284aa350202c000b880000000000000000000000000000000000000000000000023fe495c30a021140540200e8284aa350202c000f880000000000000000000000000000000000000000000000023fe495c30a021140540200e0284aa350202c000f88"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "8695c30a021140540a00e8284aa354212d000b88"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "7695c30a021140540a00e8284aa354212c000f88"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨2,hex% "8695c30a020140540a00e8284aa340213f80a8507695c302020140540a00e8284aa354203f817008"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "8695c30a020140540a00e8284aa354213d000b88"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append (single data3 hit3))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 5 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S089.C037
