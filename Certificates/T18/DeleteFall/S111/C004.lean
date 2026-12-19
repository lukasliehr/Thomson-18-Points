import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 228144 through 228146 of forest segment 111 (3 roots,
walk cost 733). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S111.C004
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨9,hex% "c80298e7b4e5811230ac5101d6c5344e2c131418811bcfe9316994102021140500a00eaa98a82d40154010b800000000000000000000000000000000000000000000000023fe6994102021140500a00eaa98a80d40154010b901114ac076060278dc469546824e51adc17c580110c85361c51c6994102021140500a00caa9ca80d40154010b900000000000000000000000000000000000000000000000023fe6994102021140500a00caa9ca80d40154010b800000000000000000000000000000000000000000000000023fe6994102021140500a00caa98a80d40154010b901ee60127320b02446b6a841322301bc826a98b49ca103a7c0976194102021140500a00eaa98aa2d40154010b800c80298e7b4e5811230ac5101d6c5344e2c131418811bcfed316194102021140500a00eaa98a82d40154010b900000000000000000000000000000000000000000000000023fe6194102021140500a00eaa18aa2d40154010b800000000000000000000000000000000000000000000000023fe6194102021100500a00eaa98aa2d40154010b80"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "76994102121140500a00eaa9caa2d40154010f80"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "66994102021140500a00eaa9caa2d40154010f90"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "86994102121140520a00eaa9caa2d40154010b80"⟩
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
end Thomson18.Deletion.Images.Fall.S111.C004
