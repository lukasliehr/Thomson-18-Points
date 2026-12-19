import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 236158 through 236228 of forest segment 115 (21 roots,
walk cost 1377). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S115.C049
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨6,hex% "1ee391704c50d1b0061142a53230419a05a5e4138e3097b981d69dc10a021140540a00e2a84aa0d4000c100b880c5244476056080de9535c871ca112d232019183ccd5208a10669dc10a021140500a00e2a84aa054010a1007880000000000000000000000000000000000000000000000023fe69dc10a021140500a00e2a84aa05401081007880000000000000000000000000000000000000000000000023fe699c10a021140440a00e2a84a82c2802b80a0180000000000000000000000000000000000000000000000023fe699c10a021140440200e2a84aa2c2802b80a0180000000000000000000000000000000000000000000000023fe689c10a021140540200e2a84aa2c2808380aa08"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "8699c10a021140140a00ea884aa2d6800b902a48"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "8699c10a021140540a00eaa84aa2d2800b802918"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "8699c10a021140540a00eaa84aa2c2800b80a918"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "5699c10a021140540a00eaa84aa2c2802b80a118"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨6,hex% "869dc10a021140540a00eaa84aa0540184100f98869dc10a021140540a00eaa84aa0540185100b98869dc102020148540a40eaa84aa054018a115580869dc10a020140540a00eaa84aa054018a111788869dc10a021140540a00eaa84aa054018a1107887699c10a021140540a00eaa84aa2c2808390aa08"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨3,hex% "869dc10a020140540a00eaa84aa0540195100b98869dc10a021140540a00eaa84aa054018e100788869dc10a021140540a00eaa84aa054018c100f88"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨3,hex% "869dc10a020140540a00eaa84aa0540198101f88869dc10a020140540a00eaa84aa054019c100f88869dc10a020140540a00eaa84aa0540194100f98"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨3,hex% "769dc10a021140540a00eaa84aa0d4010e100788869dc102021140540a00eaa84aa0d4010f915400869dc10a020140540a00eaa84aa054019a101788"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨1,hex% "769dc10a021140540a00eaa84aa0d4010c100f88"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def data9 : Packet := ⟨1,hex% "869dc10a021140540a00eaa84aa0d4010d100b88"⟩
theorem hit9 : Packet.valid table data9 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8,data9]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append ((single data8 hit8).append (single data9 hit9))))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 21 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S115.C049
