import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 165046 through 165065 of forest segment 80 (9 roots,
walk cost 718). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S080.C004
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨14,hex% "13fe695c11a021140520a00e02842a65420a1802a880a1629a01112e89a0742de3394286bc4e48c868a80b831628d3695c11a021140520a00e02842a61420a1802a8820a60daf2381112ce50a0c94458a6bcd0008a122dc71a7d4928695c11a021140520a00a02842a65420a1802a88000000000000000000000000000000000000000000000001ffe695c11a021140520800e02942a74420a1802a880000000000000000000000000000000000000000000000013fe695c11a021140520800e02942a65420a1802a88000000000000000000000000000000000000000000000001ffe691c11a021140520a00e02842a65421a1802a880000000000000000000000000000000000000000000000017fe295c11a021140520a00e02942a74420a1802a880000000000000000000000000000000000000000000000013fe295c11a021140520a00e02942a71420a1802a880000000000000000000000000000000000000000000000013fe295c11a021140520a00e02942a55420a1802a880000000000000000000000000000000000000000000000017fe295c11a021140520a00e02942a55020a1802a8806832824481c279e0c6ae25094e91904e5c0cf032286aad517a295c11a021140520a00e02942a54420a1802a880854a14008ceb831ed345c211ca12190d7b923845405b3d8539295c11a021140520a00e02942871420a1802a880cc1a8055862281de86a5c449ca11c16e110d1601e85346d0f0295c11a021140520a00e02942855420a1802a8810f21407309a36262a72e012860349c443458b73d0a03675d76295c11a021140520a00a02942a55420a1802a88"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "6695c112020140520a40e02942a75421aa815500"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨5,hex% "8695c112020140520a00e02942a75421ab8155008695c11a020140500a00e02942a75420ab8195088695c11a021140500a00e02942a75420ab8185088695c11a021140520a40e02942a70021aa84a8508695c11a021140520a40e02942a70421aa84a810"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "8695c11a021140520a00e02942a75421a1802a88"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨2,hex% "8695c11a021140500a00e02942a70021af84a8508695c11a021140500a00e02942a70421af84a810"⟩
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
end Thomson18.Deletion.Images.Fall.S080.C004
