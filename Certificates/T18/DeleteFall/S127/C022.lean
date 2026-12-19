import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 260994 through 261000 of forest segment 127 (5 roots,
walk cost 560). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S127.C022
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨3,hex% "41311e849c6e034b162970201a830c225b14f2b93181fa70126954302022140540a00f2a8ca80b5005010178822b334907a9c5604e0120698b16971e0a008af434233100841f6954302022140540a00f2a84a80b500501017880255b520110ea3418f8a1c319881715e8689278280b8b0d64486154302022140540a00f2a8ca80b50050101788"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "86954302022140540a00faa8ca80b5001790501876954202022140540a00fa28ca80be01a8400f90"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "76954302022140540a00faa8ca80b50052101788"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "76954302022140540a00faa8ca80b50056100788"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "76954302022140540a00faa8ca80b4005e100788"⟩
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
end Thomson18.Deletion.Images.Fall.S127.C022
