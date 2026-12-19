import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 49157 through 50171 of forest segment 24 (22 roots,
walk cost 1518). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S024.C000
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨0,hex% "0"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨4,hex% "769d450a221110500a80a007caa0d6000f1003c8869d450a221110500a80a007caa0d2002d100bc8869d450a221110500a80a007c820d700552007d0869d450a221110500a80a007c820d60055200fd0"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "869d450a220110500a80a007caa0da002d100bc8"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "869d450a220110500a80a007caa0da002e1007c8"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "869d450a220110500a80a007caa0dc001e1007c8"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨4,hex% "869d470a220110500a80a007c8209d00552017d0869d470a220110500a80a007c8209f00552007d0869d470a220110500a80a007c8209e0055200fd0869d470a221110500a80a007c8209700552007d0"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "769d470a220110500a80a007caa09e000f1003c8"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "869d470a220110500a80a007caa09e000e1007c8"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨1,hex% "869d470a220110500a80a007caa09c001e1007c8"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨1,hex% "769d4702220110500a80a007caa0bc001e1007c8"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def data9 : Packet := ⟨5,hex% "869d4702320110500a80a007c820af00552007d0869d4702320110500a80a007c0a0af04542007d0869d4702320110500a80a007c0a0ad04542017d0869d470a320110500a80a007c8208f00552007d0769d4702320110500a80a007caa00f01581007d0"⟩
theorem hit9 : Packet.valid table data9 = true := by decide +kernel

def data10 : Packet := ⟨1,hex% "869d4702320110500a80a007caa0ad00169005c8"⟩
theorem hit10 : Packet.valid table data10 = true := by decide +kernel

def data11 : Packet := ⟨1,hex% "869d4702320110500a80a007caa0ad00161007c8"⟩
theorem hit11 : Packet.valid table data11 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8,data9,data10,data11]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append ((single data8 hit8).append ((single data9 hit9).append ((single data10 hit10).append (single data11 hit11))))))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 22 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S024.C000
