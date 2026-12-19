import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 259551 through 259554 of forest segment 126 (3 roots,
walk cost 546). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S126.C039
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨4,hex% "1ffe4954302020140540a00fa88ca80be0205200f800000000000000000000000000000000000000000000000013fe4954302020140540a00daa8ca80be0205200f800000000000000000000000000000000000000000000000023fe4954302020140540a00daa8ca80ba0205200b900a95a0e418546831ed889c019ca1219e9839a88b162500bd0cf4954302020140540a00da88ca80be0205200f80"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "66954302020140540a00faa8ca80be0205200f90"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "86954302020140540a00faa88a80b50605205790"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "76954302020140540a00faa88a80bd0605201790"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 3 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S126.C039
