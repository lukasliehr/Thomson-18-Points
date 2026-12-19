import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 165840 through 165844 of forest segment 80 (4 roots,
walk cost 763). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S080.C030
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨7,hex% "17fe695c11a021140500a00e02942a35420aa0087880000000000000000000000000000000000000000000000017fe695c11a021140500a00e02942a354202a0087880000000000000000000000000000000000000000000000017fe695c11a021140500a00e02902a35420aa0087882110b52b629c819c86780a28446972d8a6a0c4094e078be0579695c11a021140500a00e02902a354202a0087881230b0b1829e4681c2418eb62d253b80a88c226a20479abe86a685c11a021140500a00e02942a35420aa0087880205b9863950478e024c54d114ee035e11a56c520c48c284c2c495c11a021140500a00e02942a35420aa0087880c11c54c695c4782023a50b714e95b00d10471521e481996116495c11a021140500a00e02942a354202a008788"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "7691c11a021140500a00e82942a354258780aa08"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "7695c11a021140520a00e82942a35420aa018388"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "6695c11a021140500a00e82942a35420aa018788"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "7695c11a020140500a00e82942a35421aa011788"⟩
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
end Thomson18.Deletion.Images.Fall.S080.C030
