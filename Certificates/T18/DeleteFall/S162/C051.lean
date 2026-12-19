import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 333119 through 333133 of forest segment 162 (5 roots,
walk cost 805). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S162.C051
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨5,hex% "23fe7198402120148520a0aa9509a809480a01084380000000000000000000000000000000000000000000000023fe7198402120148520a0aa1509a809480a010851816c6946f4c14e21c06888281a9887c229580c471da20954f95a7198402120148520a0a89549a809480a01084380000000000000000000000000000000000000000000000013fe7198402120148520a0a89549a809400a01085180000000000000000000000000000000000000000000000023fe7198402120148420a0aa9549a809400a0108518"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "77198502121148520a8aa9549e00960014103038"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨2,hex% "87198502120148520a8aa9549aa09480a010813867198502121148520a8aa9549c00960014107038"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "57198502120148520a8aa9549a809480a0108538"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "77198502120148520a8aa9549a009480a0109538"⟩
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
end Thomson18.Deletion.Images.Fall.S162.C051
