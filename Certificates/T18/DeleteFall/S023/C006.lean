import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 47267 through 47307 of forest segment 23 (16 roots,
walk cost 1651). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S023.C006
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨20,hex% "1bfe695430a020110500a80a0078aa355012a8015c802582004128eb331d16a5e323c251990a139278300b8b453c59695430a020110500a80a0078aa355012a0015c80000000000000000000000000000000000000000000000023fe695430a020110500a80a0078aa255012a0015c80000000000000000000000000000000000000000000000017fe6954302120110500a80a0074aa255000bc155080000000000000000000000000000000000000000000000017fe6954302120110500a80a0074aa255000bc05d08000000000000000000000000000000000000000000000001ffe6954302020110500a80a0074aa355013a001748000000000000000000000000000000000000000000000001bfe6954302020110500a80a0074aa355013a0015c80000000000000000000000000000000000000000000000023fe6954302020110500a80a0074aa25501780007c80000000000000000000000000000000000000000000000023fe6954302020110500a80a0074aa2550174000bc80aa43a305a58468cc201c2f6b00e3a57053c458a0c408fc592f6950302120110500a80a0074aa255000bc155080000000000000000000000000000000000000000000000023fe6950302020110500a80a0074aa255016a8055c01233ac8050a28839ed604c549ca620dcb8a1e10360a132805726944302120110500a80a0078aa3550003c05d0802852ca0308e963a2f68e042848619dcf4412b6804a8b2a102c495430a020110500a80a007ca2355013e0007c01ea11a2e6220958ca021c2d6a62c02cf04284e28ccf091d310c495430a020110500a80a007ca2355003e0007c0000000000000000000000000000000000000000000000001ffe495430a020110500a80a006ca2355013e0007c00000000000000000000000000000000000000000000000023fe495430a020110500a80a006ca2355003e0007c00000000000000000000000000000000000000000000000023fe495430a020110500a802007ca2355013e0007c00000000000000000000000000000000000000000000000023fe495430a020110500a802007ca2355003e0007c00000000000000000000000000000000000000000000000023fe495430a020100500a80a007ca8355013e0007c00000000000000000000000000000000000000000000000023fe495430a020100500a80a007ca8355003e0007c0"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "8695430a020110500a80a007caa3550138001fc8"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "5695430a020110500a80a007caa355013e0007c8"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨3,hex% "7695430a020110500a80a007caa355013a8015c88695430a020110500a80a007caa355013e8005c87695430a020110500a80a007caa355013a0017c8"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨3,hex% "86954302020110500a80a007caa355017a8015c886954302020110500a80a007caa355016a0057c876954302020110500a80a007caa355016a8055c8"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "86954302020110500a80a007caa355017a0017c8"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "86954302020110500a80a007caa3550178001fc8"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "76954302020110500a80a007caa355017c000fc8"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨2,hex% "6695430a120110500a80a007caa355000bc11d0886954302020110500a80a007caa355017d000bc8"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨1,hex% "66954302120110500a80a007caa355000bc15d08"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def data9 : Packet := ⟨2,hex% "8695430a120110500a80a007caa355000fc11c0886954302120110500a80a007caa355010bc15508"⟩
theorem hit9 : Packet.valid table data9 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8,data9]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append ((single data8 hit8).append (single data9 hit9))))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 16 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S023.C006
