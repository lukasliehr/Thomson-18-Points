import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 403312 through 403381 of forest segment 196 (21 roots,
walk cost 1460). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S196.C045
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨14,hex% "17fe4954512029040500e8120a8da001581851354801a10414c290c3889c83a5eb3b8258b00d110695a90683f5bd314954512029040500e8120a8da001581851254800000000000000000000000000000000000000000000000023fe495451202904050068120a8da001581851354800000000000000000000000000000000000000000000000023fe495451202904050068120a8da001581851254800000000000000000000000000000000000000000000000023fe4954512029040400e8120a8da00158185125480125609d05c54d4186121c0f5300d43d6989c4680cae205e65464954512028040500e8120a8da001581851354800000000000000000000000000000000000000000000000023fe4954512028040400e8120a8da001581851354800000000000000000000000000000000000000000000000023fe4954512020040500e8120a8da001581851354800000000000000000000000000000000000000000000000023fe4914512028148500e8528a09e025501450103080000000000000000000000000000000000000000000000023fe4914512028148500a8528a89e025501450103080000000000000000000000000000000000000000000000023fe4914512028148500a8528a09e025501450103080000000000000000000000000000000000000000000000023fe4914512028148400e8528a09e02550145010308145835022240f0b8d159d8323d06704715344582c0c3a7f24fa4914112028148500a8528a8dc025501550103080000000000000000000000000000000000000000000000023fe4914112028148500a8528a8dc02550115010308"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "74910512028140520e8528a8de02d5055501031074910512028140520e8528a8de02550555050310"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "64914512028148500e8528a8de02d50155010308"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "8495451a029140520e8528a8de00550083118108"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "7495451a028140500e8528a8de00550083119508"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨2,hex% "8495451a028140500e8528a8de005501951003188495451a029140500e8528a8de00550183110508"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨2,hex% "84954512029040520e8128a8de005581811354807495451a029140500e8528a8de00558181110508"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "7495451a029140520e8528a89c00558181127020"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨1,hex% "64954512029040500e8128a8de00558185135480"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨8,hex% "7495c51a029140500e8528a8dc0055018311050884954712128148500e8528a8de00a1805500411884954712028140500e8528a8de00b5805500411884954712028140500e8528a8de00b5005510031884954712028140500e8528a8de009580551140188495451a028140500e8528a8de00da002b1005188495451a029140500e8528a89c00d5810512702084954512029040500e8128a8de00d58105135480"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def data9 : Packet := ⟨1,hex% "7495c51a029140520e8528a8dc00550181100318"⟩
theorem hit9 : Packet.valid table data9 = true := by decide +kernel

def data10 : Packet := ⟨1,hex% "7495c51a029140500e8528a8dc00558181110508"⟩
theorem hit10 : Packet.valid table data10 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8,data9,data10]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append ((single data8 hit8).append ((single data9 hit9).append (single data10 hit10)))))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 21 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S196.C045
