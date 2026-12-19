import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 212379 through 212387 of forest segment 103 (6 roots,
walk cost 1248). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S103.C044
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨3,hex% "20369ca01110a4adec899c11c4a1790c83a5c26aa0b031e4c0749d4702120140540a00e8a88aa340101f815800000000000000000000000000000000000000000000000001ffe499470a021140540a00e8a8808340910f845420000000000000000000000000000000000000000000000001ffe499470a021140540200e8a880a340910f845420"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨3,hex% "749d470a121140540a00e8a88aa340910e000788849d470a121140540a00e8a880a340910f845420849d470a121140540a00e8a88a8340910f800530"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "749d4702120140540a00e8a88aa340901f815808"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "749d470a120140540a00e8a88a8340911f800530"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "649d470a120140540a00e8a880a340911f845420"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append (single data3 hit3))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 6 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S103.C044
