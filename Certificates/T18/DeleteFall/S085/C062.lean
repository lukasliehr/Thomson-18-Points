import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 175162 through 175217 of forest segment 85 (25 roots,
walk cost 1409). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S085.C062
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨17,hex% "e51320e33c280248a1c56d1354c038243222b8146f49f4ac0e69d450a220140500a00e8298020de0455200f80000000000000000000000000000000000000000000000001bfe69d450a220140500a00e8298020dc0455200f900e51320e33c280248a1c56d1354c038243222b8146f49e8ac1969d450a220140500a00e8298020dc04552007900000000000000000000000000000000000000000000000017fe69d450a220140500a00e8298020da0455202b9000d138c4195815a22951e0f2840e824e32184d5316f4444504f69d450a220140500a00e8298020da0455200b90164325d0544ad0b0071206f5300d41a2b7088f4c0233946382469d450a220140500a00e8298020d80455200f900000000000000000000000000000000000000000000000023fe695450a221140500200e828caa0d2002b8005180000000000000000000000000000000000000000000000023fe695450a221140500200e8284aa0d2000b8025180b03446a59180685e770909740a33a56c0048f8a9a2321b0c48695450a220140500a00e8298020da0455202b900c22a22d3b03002c6a23d2e6a040628c40b97178cb049c13588695450a220140500a00e8294020da04542027900000000000000000000000000000000000000000000000023fe695450a021140500200e828caa0d2002b8025180000000000000000000000000000000000000000000000023fe49d450a221140500200e828caa0d2002d000b880000000000000000000000000000000000000000000000023fe49d450a221140500200e828caa0d2002b8005180000000000000000000000000000000000000000000000023fe49d450a021140500200e828caa0d2002b8025180000000000000000000000000000000000000000000000023fe49d440a221140500200e828caa0d2002b8025180000000000000000000000000000000000000000000000023fe49d410a221140500a00e828caa0d2002c100b880000000000000000000000000000000000000000000000023fe49d410a221140500200e828caa0d2002d100b88"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "869d450a221140500a00e829caa0d2002b900518869d450a221140500a00e829caa0d2800b902818"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "469d450a221140500a00e829caa0d2002b802518"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "869d450a221140500a00e829caa0d2000f902818"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "169d450a221140500a00e829caa0d2002d100b88"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨8,hex% "869d450a220140500a00e829caa09c01a0101f90869d450a220140500a00e829caa09d01a0101790869d450a220140500a00e829caa05e0190100f90869d450a220140500a00e829caa05a0190102f90869d450a220140500a00e829caa05a8190102b90869d450a221140500a00e829caa0d6000b800d18869d450a221140500a00e829caa0d6000b900518869d450a221140500a00e829caa0d2002c100f88"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "769d450a220140500a00e829caa09e01a0100f90"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨2,hex% "869d450a220140500a00e829caa09a81a0102b90869d450a220140500a00e829caa09a01a0102f90"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨4,hex% "869d450a220140500a00e829c020da8455202b90769d450a220140500a00e829c020dac455202a90869d450a220140500a00e829ca20de0015200f90869d450a220140500a00e829ca20da0015202f90"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨1,hex% "669d450a220140500a00e829c020da0455202f90"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def data9 : Packet := ⟨2,hex% "669d450a220140500a00e829c020dc0455201f90769d450a220140500a00e829c020de0455200f90"⟩
theorem hit9 : Packet.valid table data9 = true := by decide +kernel

def data10 : Packet := ⟨1,hex% "669d450a220140500a00e829c820dac055202a90"⟩
theorem hit10 : Packet.valid table data10 = true := by decide +kernel

def data11 : Packet := ⟨1,hex% "769d450a220140500a00e829c820da8055202b90"⟩
theorem hit11 : Packet.valid table data11 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8,data9,data10,data11]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append ((single data8 hit8).append ((single data9 hit9).append ((single data10 hit10).append (single data11 hit11))))))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 25 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S085.C062
