import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 212230 through 212258 of forest segment 103 (7 roots,
walk cost 532). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S103.C018
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨4,hex% "1672b04a225e880626701a329d230ba2c522047ac0d30899c53499450a021140540200e8a88aa34091aa010780051611e70a0101b94d49566821a623c251a980138f15a5d9882499450a020140540a00e8a88aa34011aa0117800000000000000000000000000000000000000000000000017fe4994502020140440a40e8a88aa34094aa8155002053b86b429e4881a1608c93c52e28d8a02de1821a221bb59494994502020140440a40e8a88aa24094aa815500"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "7499450a020148540a00e8a88aa34095aa011780"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "7499450a021140540a00e8a88aa34095aa010788"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "8499450a021148560a40e8a88a834095aa000530"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "74994502020140540a40e8a88aa34095aa815580"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨3,hex% "8499450a021140540a00e8a88aa34095ae0007887499450a021140560a00e8a88aa34095a1802a887499450a021140560a40e8a88a834095aa800530"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append (single data4 hit4)))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 7 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S103.C018
