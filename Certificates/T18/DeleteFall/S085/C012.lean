import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 174416 through 174441 of forest segment 85 (11 roots,
walk cost 639). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S085.C012
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨6,hex% "1bfe6954102220140420a40e8298aa35401aa805500000000000000000000000000000000000000000000000001bfe6950102220140420a40e8298aa35401aa8155000000000000000000000000000000000000000000000000017fe6944102220140420a40e8298aa35401aa8055000eb106116390a3012323cad6344a02e082a62708c8f719911c14954102220140520a40a828caa35401aa805500000000000000000000000000000000000000000000000001bfe4950102220140520a40e828caa35401aa8155001c30b1487a604881a2394cb3a5712b80d5306112204798d9d104950102220140520a40a828caa35401aa815500"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "76954102220140520a40e829caa35401aa815500"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨4,hex% "7695410a221140500a00e829caa35400ab8185087695410a221140520a40e829c8235401aa8055208695410a221140520a40e829c0a35401aa84542076954102221140520a40e829caa35401aa815400"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨5,hex% "8695410a220140500a00e829caa35400af8194088695410a221140520a00e829c0a35401ab84542086954102221140520a00e829caa35401ab81540086954102220140520a00e829caa35401ab8155007695410a220140500a00e829caa35400ab819508"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "8695410a221140500a00e829c8235401af805520"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append (single data3 hit3))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 11 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S085.C012
