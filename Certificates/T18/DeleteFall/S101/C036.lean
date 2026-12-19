import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 207035 through 207053 of forest segment 101 (8 roots,
walk cost 547). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S101.C036
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨12,hex% "1ffe689050a021140500a00e8a9ca2242c55000aa9016e618483a62a80de4680a149cb01be285316e090cd00b13822689050a021140500a00e8a98aa2c2855000aa90000000000000000000000000000000000000000000000001ffe689050a021140500a00e8a98aa2c2455000aa900000000000000000000000000000000000000000000000013fe689050a021140500a00e8a98aa2c0c55000aa900000000000000000000000000000000000000000000000013fe689050a021140500a00e8a98aa242c55000aa900000000000000000000000000000000000000000000000017fe689050a021140500a00e8a8caa2c2855000aa900000000000000000000000000000000000000000000000017fe689050a021140500a00e8a8caa2c0c55000aa90000000000000000000000000000000000000000000000001bfe689050a021140500a00e8a8caa242c55000aa90000000000000000000000000000000000000000000000001bfe689050a021140500a00e0a8caa2c0c55000aa9016029dca4c1111b44c2182f4280d3122c5a5c278ce50c32f4e2689050a021140500800e8a98aa2c0c55000aa90000000000000000000000000000000000000000000000001bfe499050a021140500a00e8a9ca22c2855000aa900000000000000000000000000000000000000000000000013fe499050a021140500a00e8a9ca2282c55000aa90"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "8699050a021140500a00e8a9caa2d20550002f908699050a021140500a00e8a9caa2d60550000f90"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "8699050a021140500a00e8a9caa2c2c55000aa90"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨5,hex% "8699450a021140500a00e8a9c0a2d2c454202a908699450a021140500a00e8a9c0a2d20454202f907699450a021140500a00e8a9c0a2d60454200f9086990502021140500a00e8a9caa2c2c55400aa908699050a021140500a00e8a9caa2c3c55000aa10"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 8 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S101.C036
