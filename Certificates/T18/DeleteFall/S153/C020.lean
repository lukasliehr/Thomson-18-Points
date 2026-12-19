import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 313822 through 314283 of forest segment 153 (48 roots,
walk cost 1711). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S153.C020
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨2,hex% "30b569628822a1c7341f10082572daa618833a6087c77e46269dc10a020100540a8aa00e0aa0d4000f401c180000000000000000000000000000000000000000000000013fe495c30a020100540a8aa00e4aa370003e000748"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "7495c30a020100540a8aa00e4aa3704138001f48"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "7495c30a020100540a8aa00e4aa370413e000748"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "7495c30a020100540a8aa00e4aa370413a001748"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨5,hex% "7495c302120100540a8aa00e4aa370400f415c086495c30a120100540a8aa00e4aa370400f411c088495c302020100540a8aa00e4aa370417c000f488495c302020100540a8aa00e4aa3704178001f488495c302020100540a8aa00e4aa370417a001748"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "7495c302120100540a8aa00e4aa370415a001748"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨7,hex% "86998502120108540a8aa00e4aa2d4055600074886998502120108540a8aa40e4aa2d4055040154886998502120108540a8aa00e4aa2d4055401074886998502021100560a8aa00e4aa2d40554010b5086998502021100560a8aa40e4aa2540554050a508495c302120108540a8aa00e4aa37040074156087495c302120100540a8aa00e4aa370415e000748"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨7,hex% "8699c50a121100540a8aa00e4aa2d40007410e088699c50a120100540a88200e4aa2d4011f402ac08699c50a020108540a8aa00e4aa2d40117410a108699c50a120100540a8aa00e4aa2d40017411a0886998502120108540a8aa00e4aa2d4054240554886998502120108540a8aa00e4aa2d4055240154876998502120108540a8aa00e4aa2d40552001748"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨10,hex% "869dc50a020100540a8aa00e4aa052a194102a50869dc50a020100540a8aa00e4aa050a195102a50869dc50a021100540a8aa00e4aa050a185102a508699c50a021100540a8aa00e4aa2c280a1502a488699c50a021100540a8aa00e4aa2d2002d100b488699c50a021100540a88200e4aa2c2802ac0ab5076998502020108540a8aa00e4aa2d505540107488699c50a021100540a88200e4aa2d4010f502ac08699c50a121100540a88200e4aa2d4010f402ac08699c50a021100540a8aa00e4aa2d4000f410c18"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨3,hex% "769dc50a020100540a8aa00e4aa0560194100f50869dc50a020100540a8aa00e4aa0520194102f50869dc50a020100540a8aa00e4aa0528194102b50"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def data9 : Packet := ⟨8,hex% "869dc50a020100540a88200e4aa0dc002ac01f50869dc50a020100540a88200e4aa0de002ac00f50869dc50a021100540a8aa00e4aa0d6000e100748869dc50a021100540a8aa00e4aa0d60007500a18869dc50a021100540a8aa00e4aa0d2002d100b48769dc50a021100540a88200e4aa0d6002ac00f50869dc50a020100540a8aa00e4aa0d60114100f50869dc50a020100540a8aa00e4aa0570194100750"⟩
theorem hit9 : Packet.valid table data9 = true := by decide +kernel

def data10 : Packet := ⟨4,hex% "869dc50a020100540a8aa00e4aa0dc001a101748769dc50a020100540a8aa00e4aa0de000e100748769dc50a020100540a8aa00e4aa0dc000f401c18769dc50a020100540a8aa00e4aa0da002a402558"⟩
theorem hit10 : Packet.valid table data10 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8,data9,data10]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append ((single data8 hit8).append ((single data9 hit9).append (single data10 hit10)))))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 48 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S153.C020
