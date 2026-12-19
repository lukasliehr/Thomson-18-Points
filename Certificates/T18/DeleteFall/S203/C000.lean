import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 415790 through 417723 of forest segment 203 (27 roots,
walk cost 988). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S203.C000
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨8,hex% "23fe695410a028150500f940aa815604281101014180000000000000000000000000000000000000000000000023fe695410a028150500b940aa815604281101014180000000000000000000000000000000000000000000000023fe695410a028140500f940aa815604281101014180000000000000000000000000000000000000000000000023fe695410a028110500f940aa815604281101014180000000000000000000000000000000000000000000000023fe691410a028150500f940aa815604281901014180000000000000000000000000000000000000000000000023fe691410a028150500b940aa815604281901014180000000000000000000000000000000000000000000000023fe691410a028140500f940aa815604281901014180000000000000000000000000000000000000000000000023fe691410a028110500f940aa81560428190101418"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨6,hex% "76910102128158520f911aa0b502aa8054820a408695410a029150500f9512a0c008d4010f120a608695410a029150500f9512a0c00854018f120a60769d430a128150500f810aa801e08c1014345480769d4302028150500f810aa80d40b0145480572086990102028158500f950aa83542c01550011708"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨8,hex% "86914102029150520f9512a0b560aa020a06084886910102029150520f951a20b562aa00a8420a408691010a029150520f951a20b562a800a8420a408691410a028150500f951aa0b5408b9208420a088691410a028150500f951a20b5408b90a8420a4086910102029158520f951a20b542aa00a8420a408691410a029150500f951a28b50007810c30a84086914102128158500f951aa0b5008b8150120a40"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "6695410a028150500f951aa81560429190101418"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨6,hex% "869d4702328150500f810168290a2a0404901740769d4702328150500f81005c0208a8110a74548086994502328158500f9516a022e028110031401886954302328158500f951aa022e008114030501886994102228158500f950aa0b5008b810a21501086954302128158500f9112a02ae02a420a060848"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨3,hex% "849d470222a150500d151a12290094101f2050288495450a22a150500d151a125408da000f102818849d470222a150500d151012d088b40058101f08"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "749d470222a150500d151a122900941058201f08"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨2,hex% "869d470222a150500d95007c0a08a011281008788491010a22b150500d951a22b502a8010f20a840"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append (single data6 hit6)))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 27 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S203.C000
