import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 182180 through 182263 of forest segment 88 (11 roots,
walk cost 738). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S088.C082
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨12,hex% "17fe6958302120148540a00e8284aa250042851558003088dc52280f12cec321a97c10d090ca008a362dc78a780d6d6958302020148540a00e8284aa25004285155800000000000000000000000000000000000000000000000023fe6950302120148540a00e8284aa25004285155800e11b12f721a2301442c5701018b4b8256aa27191e881b66c28495c302020140540a00e8284aa2742138001f8002b68dc71180523151825e820c2d79a051018a41dcb8a751073495c302020140540a00e82842a2742178001f8002578dc71180d231515a608205ed418651018a81dcb8a751473495c302020140540a00e82842a27421780017881a80bcb1831c649c821a80b62dc98a8023c0c8694647875c56c495c302020140540a00e82842a2742138001f8004e6116101c684b551796062047033da53a1401393162feb448495c300020140540a00e8284aa2742178001f80166225b17b20750ca01202e625606aa27709102bcc3091070584954302020140540a00e8284aa3740178001f800000000000000000000000000000000000000000000000023fe4954302020140540a00e8284aa3740138001f800a92298f13a2d81c283016349d8a4342e810c38bc0b2883e5b54954302000140540a00e8284aa3740178001f801280b9716aa05790e01984c624ee581aa8c0a2418617931b8e14954300020140540a00e8284aa3740178001f80"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "8495c302020140540a00e8284aa374216a8055886495c30a020140540a00e8284aa3742138001f88"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "7495c302020140540a00e8284aa3742178001f88"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨3,hex% "8495c30a121140540a00e8284aa324210f84a8108495c30a120140540a00e8284aa374200f811c087495c302020140540a00e8284aa374217c000f88"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨3,hex% "7495c302120148540a40e8284aa324215584a8108495c302120140540a00e8284aa374214a8055886495c30a120140540a00e8284aa320211f84a850"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "8695c10a021140560a40e8284aa250062851aa80"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "7695c302120148540a40e8284aa2500628515580"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append (single data5 hit5))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 11 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S088.C082
