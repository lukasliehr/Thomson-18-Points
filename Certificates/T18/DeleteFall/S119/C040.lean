import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 244114 through 244276 of forest segment 119 (11 roots,
walk cost 1008). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S119.C040
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨0,hex% "0"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "749d4302122140540a00eaa88a8342115e000788"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "749d4302122148540a00eaa88a83421007815608"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨3,hex% "8695410a023140540a00eaa8ca834021ad000b888695410a023140540a00eaa8ca834021a5002b88749d4302122148540a00eaa88a83421017815208"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨2,hex% "86954302022140540a00eaa8ca8340202b8175087695430a022140540a00eaa8ca8340202b813508"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨2,hex% "8695430a023140540a00ea08ca8340212f80aa4086954302022140540a00eaa8ca8340202f817408"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "7695430a023140540a00eaa8ca8340212d000b88"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "8695430a022140540a00eaa8ca8340213d000b88"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append (single data6 hit6)))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 11 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S119.C040
