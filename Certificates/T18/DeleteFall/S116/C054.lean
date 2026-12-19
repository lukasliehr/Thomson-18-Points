import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 238312 through 238316 of forest segment 116 (4 roots,
walk cost 725). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S116.C054
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨10,hex% "22a6a0a31112b831e6704e089ca3799104b8246a98b100e8408699410a020140540a00eaa88aa2d4001f81181022a6a0a31112b831e6704e089ca3799104b8246a98b10345033699410a020140540a00eaa88aa0d4001f8118100000000000000000000000000000000000000000000000023fe699410a020140540a00eaa88aa0d4001d8118100000000000000000000000000000000000000000000000023fe699410a020140540a00e2a88aa0d4001f8118101a172900208a733d7062623090cf88cae135074ac0a83048415699410a020140500a00eaa8caa2d4001f8118100e072984194460b531441eb2082f3340e28e28531693c36b833699410a020140500a00e2a8caa2d4001f8118100000000000000000000000000000000000000000000000023fe699410a020140140a00eaa88aa0d4001f8118100e64120c5b4ae0bc0912871034c85316223e304b82339678c0a499410a020140540a00eaa8caa2d4001f8118102047990008ca95396d89d821c5e6204a74344e4c1405b3b3052499410a020140540a00e2a8caa2d4001f811810000000000000000000000000000000000000000000000001ffe499410a020140500a00eaa8caa2d4001f811810"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "7699410a020148540a00eaa8caa2d40117810a10"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "7699410a120148540a00eaa8ca82d40117820520"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "7699410a120148540a00eaa88a82d40117860520"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "6699410a020140540a00eaa8caa2d4001f811818"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append (single data3 hit3))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 4 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S116.C054
