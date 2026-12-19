import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 173980 through 173998 of forest segment 84 (10 roots,
walk cost 592). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S084.C045
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨11,hex% "23fe695410a021140500a00e828caa15420ab8185000000000000000000000000000000000000000000000000017fe695410a020140500a00e828caa35420ab8195000000000000000000000000000000000000000000000000013fe695410a020140500a00e828caa15420ab8195000000000000000000000000000000000000000000000000023fe695410a020140400a00e8298aa15420ab819500000000000000000000000000000000000000000000000001bfe691410a021140500a00e828caa35420ab8185000000000000000000000000000000000000000000000000023fe691410a020140500a00e828caa15420ab8195000000000000000000000000000000000000000000000000023fe691410a020140400a00e8298aa15420ab81950018b3810a1447023cae684c9520c41c60c035e129d2b13b84820685410a020140500a00e828caa35420ab8195000000000000000000000000000000000000000000000000023fe685410a020140500a00e828caa35400ab8195000000000000000000000000000000000000000000000000023fe685410a020140500a00e828caa35020ab819500181729002096789a056a5e33942f1c52e1350622c0a831500a4685410a020140500a00e828caa25420ab819500"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "8695410a021140520a40e829c0a35421aa84542086954102021140520a40e829caa35421aa815400"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "7695410a021140520a40e829c8235421aa805520"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "7695410a021140500a00e829caa35420ab818508"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "7695410a020140500a00e829caa35420ab819508"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨5,hex% "8695410a021140520a00e829c8235421ab8055208695410a021140520a00e829c0a35421ab84542086954102021140520a00e829caa35421ab81540086954102020140520a00e829caa35421ab8155008695410a020140500a00e829caa35421ab811508"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append (single data4 hit4)))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 10 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S084.C045
