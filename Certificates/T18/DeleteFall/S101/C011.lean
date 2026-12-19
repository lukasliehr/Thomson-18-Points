import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 206903 through 206936 of forest segment 101 (9 roots,
walk cost 378). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S101.C011
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨7,hex% "8a1a0cc7b60e89520584473a568530702b80d345e111054c87699050a021140520a00e8a98aa0c1455000aa10161391ed43071040aa124ce419a062a2412de12b92381fba086699050a021140520a00e8a8caa0c1455000aa101033a9c981a2f12c0c2b4814ad0d110ce645ea1860701501493689050a021140520a40e8a98aa241455000aa100000000000000000000000000000000000000000000000013fe689050a021140520a40e8a8caa241455000aa101a6111438322b3810e2a42f4ac048a90d114f01b98f09b2d5b1689050a021100520a40e8a98aa241455000aa100000000000000000000000000000000000000000000000023fe6190502020140420a40e8a98aa2d505500115081515a006395a470de960a01804a748df12396c520c203776193499050a021140520a00e8a8caa0c1455000aa10"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨3,hex% "8699450a021140520a00e8a9caa055458011019886994502020140520a40e8a9caa0d5458011550086990502021140520a40e8a9caa0d54580155400"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨2,hex% "8699050a021140520a40e8a9caa2c0455000aa9076990502020140520a40e8a9caa2d54550011508"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "8699050a021140520a40e8a9caa2c1455000aa10"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨3,hex% "86990502021140520a40e8a9c022d5455404552086990502021140520a40e8a9c0a2d5455404542086990502020140520a40e8a9caa2d54554010508"⟩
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
end Thomson18.Deletion.Images.Fall.S101.C011
