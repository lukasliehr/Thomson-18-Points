import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 332908 through 333003 of forest segment 162 (11 roots,
walk cost 462). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S162.C037
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨6,hex% "e533942581816a22f226032848e3a56d11a2f80c0c4291744a7198502101148520a8aa1549c000c011c1038300d0589a57262a604e0790684c06b69de8500b16082e312b11727198502101148520a0aa1549c000c011c10383011170d265320d79c8258405824ef4286b6c4cc015c4104abc1e7198500101148520a8aa1549c000c011c10783018379d50744055a4861050d531eb044ed305c44160312672da87198500101148520a8aa1549c000c011c107810025325c260da03a91123e0b2044d4ac06714ef80d4c8a1490a87198500101148520a0aa1549c000c011c107830000000000000000000000000000000000000000000000001bfe3198502101148520a8aa9549c000c011c107830"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨6,hex% "87198502121148520a8aa9549a000c011c10b83077198502121148520a8aa9549e0008111c10283887198502121148520a8aa9549c00ac011410683087198502121148520a8aa9049d00ac11141055408719850a121148520a8aa904950204155810554087198502021048520a8aa9149f008f0054501830"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "77198502121148520a8aa9549c000c011c107830"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨3,hex% "77198502121148520a8aa9549c008c011410783087198502121148520a8aa9549a008c011410b83087198502121148520a8aa9049f008c1114105540"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "87198502121148120a88a9049f008e112a805540"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append (single data3 hit3))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 11 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S162.C037
