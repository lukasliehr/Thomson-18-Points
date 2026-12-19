import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 340262 through 340270 of forest segment 166 (5 roots,
walk cost 725). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S166.C062
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨9,hex% "e88996050e02785cc495a47a4e5091ab1c22e10148330c1c53519040a021148520a8aaa049e026a811a00282810e08d702c4cf3a4446a80c53110181a2344e9591c578475c7e519040a021148520a8aaa049e026a810a0038280000000000000000000000000000000000000000000000017fe511040a021148520a8aaa048e026a2680613a000000000000000000000000000000000000000000000000023fe511040a021148520a8aaa048a026a24a0612a200000000000000000000000000000000000000000000000023fe511000a021148520a8aaa048e026a26a0412a200000000000000000000000000000000000000000000000023fe511000a021148520a8aaa048e026a26a0403a200000000000000000000000000000000000000000000000023fe419050a021148520a8aaa049a026a810a0038280e88996050e02785cc495a47a4e5091ab1c22e10148332c311f419040a021148520a8aaa049e026a811a00282800540a0d7b8e408d2b331510356a608812bd23820ce3c7124d4419040a021148520a8aaa049e026a810a003828"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "7511040a021148520a8aaa048c026aa6a0617a20"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "6511040a021148520a8aaa048f026aa6a0611a20"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "6511040a021148520a8aaa048e026aa6a0613a20"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨2,hex% "7519050a021148520a8aaa049e026aa11a0038288519050a021148520a8aaa049e026aa11a202828"⟩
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
end Thomson18.Deletion.Images.Fall.S166.C062
