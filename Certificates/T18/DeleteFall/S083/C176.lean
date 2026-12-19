import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 171366 through 171382 of forest segment 83 (9 roots,
walk cost 755). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S083.C176
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨1,hex% "71485cc334af2400a5a0478190d530647880b49e21715cf9806950102220140400a40e8294aa35401aa815500"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "5695c102220140520a40e8294aa35401aa815500"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨2,hex% "7695c10a221140500a00e8294aa35400ab8185088695c102221140520a40e8294aa35401aa815400"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨3,hex% "8695c102220140520a00e8294aa35401ab8155008695c10a220140500a00e8294aa35401ab8115086695c10a220140500a00e8294aa35400ab819508"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨3,hex% "8695c10a220140500a00e8294aa35400af8194088695c10a221140520a00e8294aa35401a1002b888695c102221140520a00e8294aa35401ab815400"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append (single data3 hit3))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 9 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S083.C176
