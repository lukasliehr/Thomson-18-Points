import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 174063 through 174078 of forest segment 84 (9 roots,
walk cost 567). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S084.C057
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨1,hex% "17fe695430a020140500a00e828caa350213d000b80"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨3,hex% "8695430a021140500a00e829c0a354212f84542086954302021140500a00e829caa354212f81540086954302020140500a00e829caa354212f815408"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "7695430a021140500a00e829c82354212f805520"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨2,hex% "7695430a021140500a00e829caa354212c000f887695430a021140500a00e829caa354212d000b88"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨2,hex% "7695430a020140500a00e829c82354213f8055208695430a020140500a00e829c0a354213f845420"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "7695430a020140500a00e829caa354213d000b88"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append (single data4 hit4)))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 9 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S084.C057
