import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 213333 through 213351 of forest segment 104 (8 roots,
walk cost 945). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S104.C053
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨10,hex% "1117988208ce9729ab8158080de7284864452e1354c5837bc0a69d4702020140540a00e8a88aa09c0150100f90000000000000000000000000000000000000000000000001bfe69d4702020140540a00e8a88aa09c01501007900000000000000000000000000000000000000000000000017fe69d4702020140540a00e8a88aa09a0150100f90184585ed3c4d02a8091a04e521a0645e6209693c06171501c2e69d4702020140540a00e8a88aa0980150100f90000000000000000000000000000000000000000000000001bfe69d4702020140540a00e0a88aa09c0150100f9002d32140110e572df162603204a780ccd1392f4280b8b31606969d4702020140540200e8a88aa09a0150100f90000000000000000000000000000000000000000000000001bfe29d4702020140540a00e8a8ca809a0150100b900000000000000000000000000000000000000000000000023fe29d4502020140540a00e8a8ca809a0150100f900000000000000000000000000000000000000000000000023fe29d4502020140540a00e8a8ca809a0150100b900000000000000000000000000000000000000000000000023fe29d4502020140540a00e8a8ca80980150100f90"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "769d4702020140540a00e8a8caa01c0170101f90"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "869d4702020140540a00e8a8caa01f0170100790"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "769d4702020140540a00e8a8caa01d0170101790"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "769d4702020140540a00e8a8caa09e0150100f90"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨3,hex% "869d470a020140540a00e8a8caa08d0128101790769d4702020140540a00e8a8caa09d0150101790769d4702020140540a00e8a8caa09c0150101f90"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "869d470a020140540a00e8a8ca809e0205200f90"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append (single data5 hit5))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 8 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S104.C053
