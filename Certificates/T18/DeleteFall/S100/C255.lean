import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 206198 through 206259 of forest segment 100 (20 roots,
walk cost 2260). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S100.C255
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨18,hex% "123814e20208f5396d899811bd06204a78a9a27260c02de3c6069dc70a020140500a00e8a90aa0950007801418000000000000000000000000000000000000000000000001bfe69dc70a020140500a00e8a10aa09d00078016181ae29d31831eb328232080862d308a906681c778c822854807369dc702020100500a00e8a90aa0b500158012980000000000000000000000000000000000000000000000023fe69dc702020100500a00e8a90aa0350015801298000000000000000000000000000000000000000000000001bfe69dc700020140500a00e8a90aa0b4005a101780000000000000000000000000000000000000000000000001bfe69dc700020140500a00e8a90aa094005a1017800000000000000000000000000000000000000000000000023fe69dc700020140500a00c8a90aa0bd00158012880000000000000000000000000000000000000000000000023fe69dc700020140500a00c8a90aa0b4005a8015881cf22ced8a60850ca20182c5a611601c7521a22bcc408f1098569dc700020140400a00e8a90aa0bd001580128800232de9505901a0ad3ba240a1a2225cb6186f280f0546721bf69dc700020100500a00e8a90aa0b5005280158804342cc0205474b5f173205204a3309c93bd0d02e11530e016169d8702020100500a00e8a90aa0b500158012981e1335108adc7508a30248c5b229701471350f2848680c1f82d29dc702020140500a00e8a942a0ad01281017801a312d51839894102501ccf62c0a8a5cd41c4121a0f28c2382d29dc702020140500a00e8a942a0ac0128101f8018e3a4b07ae26685001106a4b1703c540715e8688233114351129dc702020140500a00e8a94220b40015201790000000000000000000000000000000000000000000000001bfe29dc702020140500a00e8a14aa094005a1017800cc2a12f838ed0a80b2087102d8a440866b93178c22395794ec29dc702020140500a00e8a142a0ad01281017800000000000000000000000000000000000000000000000023fe29dc702020140100a00e8a942a0ac0128101f801e1335108adc7508a30248c5b229701471350f2848680c958c429dc702020100500a00e8a942a0ad0128101780"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "869dc70a020140500a00e8a94aa09f0007800618769dc70a020140500200e8a94a209f0007901528"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "769dc70a020140500a00e8a94aa09d0007801618"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨3,hex% "669dc702020140500a00e8a94aa0ad0128101790769dc702020140500a00e8a94aa0ad4128101590869dc702020140500a00e8a94aa0a54128105590"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨2,hex% "669dc702020140500a00e8a94aa0ae0128100f90669dc702020140500a00e8a94aa0ac0128101f90"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨4,hex% "769dc702020140500a00e8a94a20bc0015201f90769dc702020140500a00e8a94a20bd0015201790869dc702020140500a00e8a94a20b50015205790769dc702020140500a00e8a94a20b54015205590"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "769dc702020140500a00e8a94aa0b50052901588"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨2,hex% "869dc702020140500a00e8a94aa0b50056100788869dc702020140500a00e8a94aa0b50052101788"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨1,hex% "669dc702020140500a00e8a94aa0b4005a901588"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨1,hex% "769dc702020140500a00e8a94aa0b4005a101788"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def data9 : Packet := ⟨1,hex% "869dc702020140500a00e8a94aa0b4005e100788"⟩
theorem hit9 : Packet.valid table data9 = true := by decide +kernel

def data10 : Packet := ⟨1,hex% "769dc702020140500a00e8a94aa0b4005c100f88"⟩
theorem hit10 : Packet.valid table data10 = true := by decide +kernel

def data11 : Packet := ⟨1,hex% "669dc702020140500a00e8a94aa0bd0015801298"⟩
theorem hit11 : Packet.valid table data11 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8,data9,data10,data11]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append ((single data8 hit8).append ((single data9 hit9).append ((single data10 hit10).append (single data11 hit11))))))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 20 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S100.C255
