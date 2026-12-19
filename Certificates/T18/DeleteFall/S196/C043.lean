import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 403207 through 403308 of forest segment 196 (13 roots,
walk cost 990). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S196.C043
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨3,hex% "1bfe4914512028148500e8528a0da02d40157010a1008d01d5072625619011ac4f4b00b81c4d515c64446123cc28244914512028148500e8528a0da02d40057010a10000000000000000000000000000000000000000000000001bfe4810512128148500e8528a85a00d4051705c030"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨3,hex% "74954712128148500e8528a8da0150114300550874954712028140500e8528a8da0150112b01550874914512028148500e8528a8da015015aa015700"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "74990112028148520e8528a8da015025aa055500"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨2,hex% "64990512028140520e8528a8da02540555050b1074994112028148500e8528a8da015025aa015700"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "74890512128148500e8528a85a00d4055705c030"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "74994512028148500e8528a8da02d40157010a10"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "74994512028148500e8528a8da02d50155010308"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨4,hex% "64910512028140520e8528a8de02540555050b10849d4712028140500e8528a8da00158174100518849d471a028140500e8528a8da00158134100518849d451a028140500e8528a8da00da002b100518"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append (single data6 hit6)))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 13 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S196.C043
