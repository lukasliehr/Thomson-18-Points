import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 207268 through 207292 of forest segment 101 (8 roots,
walk cost 761). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S101.C096
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨12,hex% "1ffe69d470a021140500a00e8a98020160455200b90000000000000000000000000000000000000000000000001bfe69d470a021140500200e8a9c020170455200790000000000000000000000000000000000000000000000001bfe69d470a021140500200e8a9c020170455000790000000000000000000000000000000000000000000000001ffe69d470a021140500200e8a9c020160455000f900000000000000000000000000000000000000000000000023fe69d470a021140500200e8a98020160455200f900000000000000000000000000000000000000000000000023fe29d470a021140500a00e8a9c0201704542003900000000000000000000000000000000000000000000000023fe29d470a021140500a00e8a94020160454200f901c36a56f444ec118050a890501917a1a272d26206071977886329d470a021140500200e8a9c0201704552007900000000000000000000000000000000000000000000000023fe29d470a021140500200e8a9c020170455000790161519ec2c490024481b8ed521a20322f3102e5a46581f7343829d470a021140500200e8a9c020160455200f900000000000000000000000000000000000000000000000023fe29d470a021140500200e8a9c020160455000f900000000000000000000000000000000000000000000000023fe29d470a021140500200e829c020160455200f90"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "669d4702020140500a00e8a9caa0170174100790"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨4,hex% "769d470a021140500a00e8a9c0a0960454200f90869d470a021140500a00e8a9c02097c454040528769d470a021140500a00e8a9c02097c454200528869d470a020140500a00e8a9caa0960114100f90"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "769d470a021140500a00e8a9c0a0970454200790"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "669d470a021140500a00e8a9c020960455200f90"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "769d470a021140500a00e8a9c020970455200790"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append (single data4 hit4)))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 8 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S101.C096
