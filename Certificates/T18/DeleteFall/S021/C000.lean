import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 43960 through 45055 of forest segment 21 (22 roots,
walk cost 1706). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S021.C000
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨6,hex% "23fe69d430a020100500a00a006caa515403d000bc01c2815b133c27020891ad4c63d51680412190b7147049dc684469d430a020100500a00a006caa455413d000bc01c2815b133c27020891ad4c63d51680412190b7147049eee8fa69d430a020100500a00a006caa455403d000bc00000000000000000000000000000000000000000000000023fe69d430a020100500a00a006caa445403d000bc0185789b13402b0286921d0e629e06c5062044b80cae49f16d6569d430a020100500a00a006caa155403d000bc00000000000000000000000000000000000000000000000023fe69d430a020100500a00a006caa115403d000bc0"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨4,hex% "869d4302020100500a00a007caa555402bc17508869d430a020100500a00a007caa555402bc135087699410a020108500a40a007caa55545aa0115c086994102020108500a40a007caa55545aa0155c0"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨2,hex% "869d430a021100500a00a007caa555412e0007c8769d430a021100500a00a007caa555412d000bc8"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "769d430a020100500a00a007caa555413d000bc8"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "869d430a020100500a00a007caa555413c000fc8"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨3,hex% "769d430a020100500a00a007caa555413a8015c8869d430a020100500a00a007caa555413a0017c8869d430a020100500a00a007caa555413e0007c8"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨2,hex% "869d430a120100500a00a007caa555411e0007c8769d430a120100500a00a007caa555400bc11d08"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "769d450a021100500a80a007caa11540aac18548"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨1,hex% "769d450a021100500a80a007caa11541ad000bc8"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨1,hex% "869d450a021100500a80a007caa11541ac000fc8"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def data9 : Packet := ⟨1,hex% "769d450a021100500a80a007caa11541ae0007c8"⟩
theorem hit9 : Packet.valid table data9 = true := by decide +kernel

def data10 : Packet := ⟨2,hex% "869d4702120100500a80a007caa115400fc15c08869d470a020100500a80a007caa115413e0007c8"⟩
theorem hit10 : Packet.valid table data10 = true := by decide +kernel

def data11 : Packet := ⟨1,hex% "869d470a120100500a80a007caa115411e0007c8"⟩
theorem hit11 : Packet.valid table data11 = true := by decide +kernel

def data12 : Packet := ⟨1,hex% "869d4702120100500a80a007caa115415a0017c8"⟩
theorem hit12 : Packet.valid table data12 = true := by decide +kernel

def data13 : Packet := ⟨1,hex% "869d4702120100500a80a007caa115415e0007c8"⟩
theorem hit13 : Packet.valid table data13 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8,data9,data10,data11,data12,data13]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append ((single data8 hit8).append ((single data9 hit9).append ((single data10 hit10).append ((single data11 hit11).append ((single data12 hit12).append (single data13 hit13))))))))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 22 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S021.C000
