import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 175547 through 175713 of forest segment 85 (40 roots,
walk cost 2335). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S085.C095
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨14,hex% "1c912991835e7404650188b62d315340e81d02204af30d1541269d4702220140500a00e8298020bc0455201f80000000000000000000000000000000000000000000000001bfe69d4302220140500a00e828c2a0b4005a1017880000000000000000000000000000000000000000000000023fe69d4302220140500a00e828c2a0b4005a1017800e92c5633094c4388f8342070c86121a981e2b7958a0824ee8069d0702220140400a00e8298020b5405520558000c3ad22184882b8d16be0a204461c1c06a1e53a56c5463445a69c4702220140500a00e8298020b504552057800000000000000000000000000000000000000000000000023fe49d4702220140500a00e828caa0bc0015800298026111e76a0a9040715316e219a058823429904b8af89dca51d49d4702220140500a00e828caa0ac00158012980000000000000000000000000000000000000000000000023fe49d4702220140500a00e828caa09c001580029816460523028b1341af720e2418832be2a688274c18072feacd149d4702220140500a00e828c2a0bc0015801a880000000000000000000000000000000000000000000000023fe49d4702220140100a00e828c2a0bc0015801a880000000000000000000000000000000000000000000000023fe49d4702200140500a00e828c2a0bc0015801a8816a620a3111268b607705e03942333e304b8886a98b103eacd149d4302220140500a00e828caa0bc0015801a880000000000000000000000000000000000000000000000023fe49d4302220140500a00e828caa0bc0005801a880000000000000000000000000000000000000000000000023fe49d4300220140500a00e828caa0bc0015801a88"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨5,hex% "769d470a220140500a00e829caa09c000f801c18869d470a220140500200e829ca209e000f901528869d470a220140500a00e829caa09e000b800d18869d470a220140500a00e829caa09e000b900518769d470a220140500a00e829c8209c0055201f90"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨6,hex% "869d4702220140500a00e829ca20bc0015201f90869d4702220140500a00e829ca20b54015205590869d4702220140500a00e829caa0ad0128101790869d4702220140500a00e829caa0a54128105590869d470a220140500a00e829caa09d0015900298869d470a220140500a00e829caa09c001a901588"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "869d4702220140500a00e829ca20be0015200f90"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "769d4702220140500a00e829c020b54455205590"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨2,hex% "769d4702220140500a00e829c020bc0455201f90769d4702220140500a00e829c020b50455205790"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "769d4702220140500a00e829c020be0455200f90"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "169d4702220140500a00e829c820b54055205590"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨1,hex% "769d4702220140500a00e829c820bc0055201f90"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨2,hex% "869d4702220140500a00e829caa0b40055100b98769d4702220140500a00e829c820be0055200f90"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def data9 : Packet := ⟨1,hex% "869d4702220140500a00e829caa0b40055804a98"⟩
theorem hit9 : Packet.valid table data9 = true := by decide +kernel

def data10 : Packet := ⟨1,hex% "769d4702220140500a00e829caa0b54050901588"⟩
theorem hit10 : Packet.valid table data10 = true := by decide +kernel

def data11 : Packet := ⟨1,hex% "769d4702220140500a00e829caa0b4005a901588"⟩
theorem hit11 : Packet.valid table data11 = true := by decide +kernel

def data12 : Packet := ⟨1,hex% "769d4702220140500a00e829caa0b4005a101788"⟩
theorem hit12 : Packet.valid table data12 = true := by decide +kernel

def data13 : Packet := ⟨1,hex% "569d4702220140500a00e829caa0bc0015801a98"⟩
theorem hit13 : Packet.valid table data13 = true := by decide +kernel

def data14 : Packet := ⟨2,hex% "869d4702220140500a00e829caa0bc001d100b88669d4702220140500a00e829caa0bc0017801a18"⟩
theorem hit14 : Packet.valid table data14 = true := by decide +kernel

def data15 : Packet := ⟨8,hex% "769d4702320140500a00e829c02007c15c145520769d4702320140500a00e829c0a007c15c145420869d470a320140500a00e829c82007c11c105520869d4702320140500a00e829c8a085c155105420869d4702320140500a00e829c0a005c15d145420869d470a320140500a00e829c0a005c11d145420869d470a320140500a00e829caa005c11c100518869d4702320140500a00e829caa005c10d115408"⟩
theorem hit15 : Packet.valid table data15 = true := by decide +kernel

def data16 : Packet := ⟨5,hex% "769d4702320140500a00e829ca20a54015205590869d4702320140500a00e829c8a0a54054205590869d4702320140500a00e829c8a0a5c054205510769d470a320140500a00e829c0a08d0454201790869d4702320140500a00e829c0a087c154145420"⟩
theorem hit16 : Packet.valid table data16 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8,data9,data10,data11,data12,data13,data14,data15,data16]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append ((single data8 hit8).append ((single data9 hit9).append ((single data10 hit10).append ((single data11 hit11).append ((single data12 hit12).append ((single data13 hit13).append ((single data14 hit14).append ((single data15 hit15).append (single data16 hit16)))))))))))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 40 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S085.C095
