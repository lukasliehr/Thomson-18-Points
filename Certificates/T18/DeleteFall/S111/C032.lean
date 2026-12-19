import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 228366 through 228384 of forest segment 111 (6 roots,
walk cost 375). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S111.C032
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨3,hex% "49230ee7a20388161518ad3a56c038a3829a20bd11218b70e2699410a021140500a00ea298aa0d4000790a8400000000000000000000000000000000000000000000000023fe699410a021140500a00ca298aa0d5010780a8400000000000000000000000000000000000000000000000013fe689410a021140500a00ca298aa255010790a840"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "7699410a020140500a00eaa9caa2d501161007888699410a020140500a00ea29caa2d5011790a840"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "6699410a021148500a00eaa9c822d50107805520"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "7699410a021140500a00ea29caa2d5010790a840"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨2,hex% "7699410a021140500a00eaa9c022d501079455206699410a021140500a00eaa9c0a2d50107945420"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append (single data3 hit3))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 6 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S111.C032
