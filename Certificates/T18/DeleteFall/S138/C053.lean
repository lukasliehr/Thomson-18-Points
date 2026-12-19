import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 284412 through 284430 of forest segment 138 (5 roots,
walk cost 291). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S138.C053
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨5,hex% "904a0c0185e5729ab89d821c127284867b84d44560531d70d0695410a021150540200caa88aa0528184102b800000000000000000000000000000000000000000000000023fe685410a021150540a00d2a8ca80528184102b800000000000000000000000000000000000000000000000023fe685410a021150540a00d2a8ca80520184102b900000000000000000000000000000000000000000000000023fe685410a021150540200d2a8caa0528184102b800000000000000000000000000000000000000000000000023fe495410a021150540200d8a8caa0528184102b80"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨3,hex% "7695410a020150540a00daa8caa055c1851114088695410a020150540a00daa8caa055c0851194087695410a120150540a00daa8caa0d4011e000788"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "6695410a021150540a00daa8caa0528184102b90"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "7695410a020150540a00daa8caa017c11411a018"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 5 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S138.C053
