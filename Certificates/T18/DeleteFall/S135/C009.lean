import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 277191 through 277282 of forest segment 135 (24 roots,
walk cost 1207). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S135.C009
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨4,hex% "12272cc0185477a20d89584194ef205c98990d10170530a802d69d410a020150540a00caa88aa09a002b80241813012cf16394f1a081018ad6410a02dc9899a2094ef20cc643969d400a020150540200caa88aa0da002b8025180000000000000000000000000000000000000000000000023fe699410a020150540200caa88aa0528194102b800c70352f740a8205821a9710298b714226a21149c6433f6dcec49d400a020150540a00caa8ca80da002b802508"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨7,hex% "769d410a020150540a00caa8caa0528194102b90869d410a020150540a00caa8caa017c11411a018869d4102021150560a00caa8caa0d48154000b90869d410a120150540a00caa8caa0d4011e000788869d410a120150540a00caa8caa0d4000f811c088699410a021150540a00caa8caa2c2802b80a1188699410a021150540a00caa8caa2c2800b80a918"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨4,hex% "869d410a021150540a00caa8caa09601a0100f90769d410a020150540a00caa8caa0d60114100f90769d410a020150540a00caa8caa0d20114102f90769d410a020150540a00caa8caa0d28114102b90"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨2,hex% "769d410a021150540a00caa8caa0d2002b802518769d410a021150540a00caa8caa0d2800b902818"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "669d410a021150540a00caa8caa0d2000f902818"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "669d410a021150540a00caa8caa0d2002c100f88"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨4,hex% "769d410a020150540a00caa8caa09c01a0101f90869d410a021150540a00caa8caa0d6000e100788869d410a021150540a00caa8caa0d6000f800c18769d410a021150540a00caa8caa0d6000b800d18"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "769d410a020150540a00caa8caa09a01a0102f90"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨1,hex% "669d410a020150540a00caa8caa0da002b802518"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨3,hex% "769d410a020150540a00caa8caa0d8002f803418869d410a020150540a00caa8caa0da000f902818869d410a020150540a00caa8caa0d8002b803518"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append (single data8 hit8)))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 24 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S135.C009
