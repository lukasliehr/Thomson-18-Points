import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 315820 through 315894 of forest segment 154 (40 roots,
walk cost 2493). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S154.C021
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨16,hex% "1bfe69d4702020100540a8aa00e8aa0ac0128101f40000000000000000000000000000000000000000000000001bfe69d4702020100540a8aa00e8aa0ac0128101750000000000000000000000000000000000000000000000001bfe69d4702020100540a8aa00e8aa08d01281017501c5345e851e016818320969725b13942b0314f80c824180544f69d4702020100540a82a00e8aa08d0128101750070484ee3204f0448b530ad3410c008837a9ab0962971ebf99469d0702020100540a82a00e8aa0a501281057400000000000000000000000000000000000000000000000017fe49d470a020100540a82a00ecaa09c001e1007480000000000000000000000000000000000000000000000017fe49d470a020100540a82a00ecaa09c001e00074800561c6a1102b345d06a1e9310251bd0c009c7829ab4c58402f49d470a020100540a82a00ecaa09c000e1007480000000000000000000000000000000000000000000000023fe49d470a020100540a82a00ecaa09c000e10064812323901789405960d61a270956e20ce98b40233e0a622b7c9649d470a020100540a82a00ecaa09c000e1003480855b8624814179a0d61e28094ee20de958046845ac4282917949d470a020100540a82a00ecaa098000e100748000000000000000000000000000000000000000000000001ffe49d470a020100540a82a00ecaa094001e1007480045a4261146c5360e8a1e719424321e77080c5412b6c4fcd6249d470a020100540a82a00ecaa08c000e1007480000000000000000000000000000000000000000000000017fe49d470a020100540a82a00ecaa01c000e1007480000000000000000000000000000000000000000000000017fe49d4702020100540a82a00ecaa09c000e1007480000000000000000000000000000000000000000000000017fe49d450a020100540a82a00ecaa09c000e100748"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨3,hex% "769d470a020100540a8aa00ecaa09c001a101748869d470a020100540a8aa00ecaa09c001a501548769d470a020100540a8aa00ecaa09c0017500a18"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "669d470a020100540a8aa00ecaa09c001e100748"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨6,hex% "869d4702020100540a8aa00ecaa03e0160100f50869d4702020100540a8aa00ecaa03c0160101f50769d470a020100540a8aa00ecaa09d0012501548769d470a020100540a8aa00ecaa09d0015500258669d470a020100540a8aa00ecaa09d0007401618769d470a020100540a8aa00ecaa09f0007400618"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "769d4702020100540a8aa00ecaa0a50128105750"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨2,hex% "769d4702020100540a8aa00ecaa0ac0128101f50769d4702020100540a8aa00ecaa0ad0128101750"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨6,hex% "769d4702020100540a8aa00e8a80b50605205750769d4702020100540a8aa00e8a80b52605205550869d4702020100540a88200ecaa0bc002ac01f50869d4702020100540a88200ecaa0bd002ac01750869d4702020100540a88200ecaa0b5002ac05750869d4702020100540a8aa00ecaa0ae0128100f50"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "669d4702020100540a8aa00e8a80bd0605201750"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨1,hex% "769d4702020100540a8aa00e8a80bc0605201f50"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨2,hex% "869d4702020100540a8aa00ecaa0b50055004358769d4702020100540a8aa00e8a80be0605200f50"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def data9 : Packet := ⟨3,hex% "769d4702020100540a8aa00ecaa0b40057404a18769d4702020100540a8aa00ecaa0b50055404258769d4702020100540a8aa00ecaa0b40055100b58"⟩
theorem hit9 : Packet.valid table data9 = true := by decide +kernel

def data10 : Packet := ⟨2,hex% "769d4702020100540a8aa00ecaa0b50052101748869d4702020100540a8aa00ecaa0b50052501548"⟩
theorem hit10 : Packet.valid table data10 = true := by decide +kernel

def data11 : Packet := ⟨2,hex% "869d4702020100540a8aa00ecaa0b4005a101748769d4702020100540a8aa00ecaa0b50056100748"⟩
theorem hit11 : Packet.valid table data11 = true := by decide +kernel

def data12 : Packet := ⟨1,hex% "769d4702020100540a8aa00ecaa0b40058101f48"⟩
theorem hit12 : Packet.valid table data12 = true := by decide +kernel

def data13 : Packet := ⟨2,hex% "769d4702020100540a8aa00ecaa0b4005c100f48769d4702020100540a8aa00ecaa0b4005e100748"⟩
theorem hit13 : Packet.valid table data13 = true := by decide +kernel

def data14 : Packet := ⟨2,hex% "769d4702020100540a8aa00ecaa0bc0015401a58869d4702020100540a8aa00ecaa0bd0015401258"⟩
theorem hit14 : Packet.valid table data14 = true := by decide +kernel

def data15 : Packet := ⟨2,hex% "869d4702020100540a8aa00ecaa0bd0017401218869d4702020100540a8a2006caa0bd0017500ac8"⟩
theorem hit15 : Packet.valid table data15 = true := by decide +kernel

def data16 : Packet := ⟨1,hex% "669d4702020100540a8aa00ecaa0bc0017401a18"⟩
theorem hit16 : Packet.valid table data16 = true := by decide +kernel

def data17 : Packet := ⟨2,hex% "869d4702020100540a8aa00ecaa0bc000f501418769d4702020100540a8aa00ecaa0bd0016100748"⟩
theorem hit17 : Packet.valid table data17 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8,data9,data10,data11,data12,data13,data14,data15,data16,data17]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append ((single data8 hit8).append ((single data9 hit9).append ((single data10 hit10).append ((single data11 hit11).append ((single data12 hit12).append ((single data13 hit13).append ((single data14 hit14).append ((single data15 hit15).append ((single data16 hit16).append (single data17 hit17))))))))))))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 40 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S154.C021
