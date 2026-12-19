import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 361731 through 362272 of forest segment 176 (34 roots,
walk cost 1384). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S176.C017
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨10,hex% "1bfe69d430a028140400e01e811554328203b0015081090c4cd73cf01280b1948c7214b600868452d10467794b508069d430a028140400e01e811154328203b0015080000000000000000000000000000000000000000000000023fe69d4102128148000e01e05055432821a80057000000000000000000000000000000000000000000000000023fe69d4102128148000e01c85115432821a8005700167685d08a80819989208af5b00d7962a2220608ce272624db26954102128148000e01e85055432821a80057000000000000000000000000000000000000000000000000023fe61d4102128148000e01e85115432821a80057000000000000000000000000000000000000000000000000023fe61d4102128148000e01e85055432821a800570012c829e8390cb700a21862d0bda70410e8b1692a86411b98a6f6154102128148000e01e85055432821a80057000000000000000000000000000000000000000000000000023fe49d4102128148000e01e85055432821a80057000000000000000000000000000000000000000000000000023fe21d4102128148000e01e85155432821a8005700"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨6,hex% "86998512128140400e01e8514542d4054b00550886998512128148400e01e8514542d405430055088495c712128148400601e85145437001530015887495c712128140400e01e851454370014b0055087495c51a028140400601e85145437001ab0115887495c51a029140420e01e85145437000ab018108"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨6,hex% "86998112120108420c01e85155440375a8055500749d4312120100400c01e85155440376d0015f00849d431a120100400c01e85155440376d0011f00869d4312120100400c01e8515544037650015f00749d4302120100400c01e85155440376d0415f008699c512128148400601e8514542d40153001588"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "8699c112120108420c01e85155440375a8015500"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨6,hex% "869dc312120100400c01e851554403714b005508769dc312120100400c01e851554403701f0158088699c11a021100420c01e85150440375ab00aa208699c11a021100420c01e85151440375ab00a8208699c112020108420c01e85155440375aa0155008699c112120100400c01e85155440375a8015f00"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨5,hex% "8699410a028140400e01e85155432825aa01170886990102128148400e01e85155432825a8055700749d430a028140400e01e051554740213f045050769d4302128140400e01e051554728205f014808769d410a021100420c01e0505547282a06e1ab00"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨2,hex% "869d410a029140400e01e85155432820a8018f086699410a029148420e01e85151432825aa00a820"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "569d4102128148400e01e85155432821a8015700"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨5,hex% "869d430a028140400e01e851554328202a013708869d410a029140400e01e85154432821af002a20769d410a029140400e01e85155432820ab018508869d410a029140420e01e85155432820ab018108869d410a029140400e01e85155432820aa018708"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨1,hex% "769d430a028140400e01e851554328213b001508"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def data9 : Packet := ⟨1,hex% "74990102129148420e01e85155436825a8055400"⟩
theorem hit9 : Packet.valid table data9 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8,data9]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append ((single data8 hit8).append (single data9 hit9))))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 34 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S176.C017
