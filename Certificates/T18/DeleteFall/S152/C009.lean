import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 312277 through 312283 of forest segment 152 (5 roots,
walk cost 576). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S152.C009
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨15,hex% "1bfe4954702120100500a8aa00f5420a524d5005550006135701a8892bc2e444ec130c4701aa40c303a56f2c6318524954702120100500a8aa00f54208524d5005510000000000000000000000000000000000000000000000001bfe4954702120100500a8aa00b5420a524d50055501606260e1446d220a13bcca5344c43e207186129d2b242a28284954702120100500a8aa00b54208524d50055500615a14f14011234a7638c94298230ded0388129e2b82677c7e4954702120100500a8aa00b54202524d5005550000000000000000000000000000000000000000000000001bfe4954702120100400a8aa00f5420a524d5005550082518ac0ac111bd278390d40cc20314f2848e6c4f05a76a8c14954702120100400a8aa00f54208524d50055100000000000000000000000000000000000000000000000023fe4954702020100500a8aa00b54208524d5005550000000000000000000000000000000000000000000000001bfe4954502120100500a8aa00f5420a524d500555014c785232a16788a06701a4395e30c1316a9045818670b2284c4954502120100500a8aa00f5420a504d5005710000000000000000000000000000000000000000000000001bfe4954502120100500a8aa00f54208524d50055501606260e1446d220a13bcca5344c43e207186129d2b243138b94954502120100500a8aa00b54208524d5005550000000000000000000000000000000000000000000000001bfe4954502120100400a8aa00f5420a524d500555012e1354488e00795060b0eb5a4f07080d894243314f1a10fd634954502120100400a8aa00f5420a504d5005550082518ac0ac111bd278390d40cc20314f2848e6c4f05a76acc14954502120100400a8aa00f54208524d5005550"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "84954702120100500a8aa00f5420a5a4d520551084954702120100500a8aa00f54a0afa454048428"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "74954702120100500a8aa00f5420a524d5205550"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "74954702120100500a8aa00f5420a504d5205750"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "74954702120100500a8aa00f5420ad24d5201550"⟩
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
end Thomson18.Deletion.Images.Fall.S152.C009
