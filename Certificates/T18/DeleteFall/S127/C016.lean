import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 260970 through 260979 of forest segment 127 (9 roots,
walk cost 600). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S127.C016
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨4,hex% "d32d02184872bd9072a29090c3815c20350f3a56c546138116954302022140540a00f2a8ca809d01501017801e41acee8a608508a1030cd5a62c009c7521a12c1e620c750216954302022140540a00f2a84a809d015010178000849963208aa0c0f17b5cc21861101a87c0ae4ad8a3c433c6c6954302022040540a00f2a8ca809d01501017800000000000000000000000000000000000000000000000023fe6954202022140540a00f208ca809e01a8400b90"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "66954302022140540a00faa8ca809d0150101790"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "8695420a022140540a00fa28ca809e81a8400b90"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "6695420a022140540a00fa28ca809e01a8400f90"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨4,hex% "7695430a022140540a00faa8ca809e0007900a188695430a022140540a00faa8ca809e800b8009188695420a022140540a00fa28ca809f01a84007908695420a022140540a00fa28ca809c01a8401f90"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "7695430a022140540a00faa8ca809c000f901418"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "7695430a022140540a00faa8ca809e000f800c18"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append (single data5 hit5))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 9 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S127.C016
