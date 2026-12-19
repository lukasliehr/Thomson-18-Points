import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 342793 through 343520 of forest segment 167 (22 roots,
walk cost 779). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S167.C030
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨3,hex% "23fe511011a023140560a8a93c29c00201142100a380000000000000000000000000000000000000000000000023fe5110118023148560a8a93c29c00201052100a3820f50583481c269e262a1642c6093b42f588c41818872b3086c1150112022140540a8a99c13546c08455040118"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨3,hex% "8699450a023140560a8a9951100400958138aa207519050a021148560a8a9b549d0089005a1048288519050a021148560a8a9b549d00280110114a38"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "8491411a023140560a8a9bc3100480958038aa20"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨4,hex% "75940112022140540a8a8bc335468084c050551875950112022140540a8a9bc335422a89010501187491411a023140560a8a9bc315440095811080387491411a023140560a8a9bc3100400958138aa20"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨5,hex% "7511011a023148560a8a9bc29d00201152100a3884910112022140560a8a9bc3a04480955504aa2085150112022140560a8a9bc335426a018011051875150112022140540a8a9bc33546c0845504011885950112022140540a8a9bc33546808455040118"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨7,hex% "769d4302120100440aaaa00f402b2a815a001748869d4302120100440aaaa00f402b2a814a005748869d4302120100440aaaa00f402b2a800f415c08869d430a020100440aaaa00f402b2a813a001748749d4302120100440aaaa00f402b6a815a001748849d430a020100440aaaa00f402b6a813a001748849d430a022100440aaaa00f402b6a002b413508"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨2,hex% "769d4302120100400aaaa00f402b2a900f415c08769d430a020100400aaaa00f402b2a913a001748"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append (single data5 hit5))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 22 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S167.C030
