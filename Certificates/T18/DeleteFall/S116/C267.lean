import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 239558 through 239563 of forest segment 116 (4 roots,
walk cost 1036). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S116.C267
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨13,hex% "1ffe699420a020140540a00ea288aa09d01a840178008f5190008ca95c18e89da219a04094ef4344e4c5405b305837699420a020140540a00ea288aa09c01a8401790200538b16ade448d01118ec6452e5814f394226a0c324217834699420a020140540a00ea288aa09501a84017900000000000000000000000000000000000000000000000023fe699420a020140540a00ea288aa09401a84017901c11c0cd89de24012522d4c5b9316004129d4d20de8818cd439699420a020140540a00ea20caa09d01a84017800000000000000000000000000000000000000000000000023fe699420a020140540a00ea208aa09f01a84007801a30acee89982281482412f5880c8a5c5091aa38e0879a40565699420a020140540a00ea208aa09d01a840178014d5a0a31112c845e6704e031ca3821f14b8246a98b10233d27699420a020140540a00ea208aa09d01a840079008f5190008ca95c18e89da219a04094ef4344e4c5405b0d081c699420a020140500a00ea28caa09c01a8401790000000000000000000000000000000000000000000000001ffe699420a020140500a00ea28caa09501a84017900000000000000000000000000000000000000000000000023fe699420a020140500a00ea28caa09401a84017900503952008cc86bd9172964240c3394226a1e9701515b38689e699420a020140500a00ea20caa09d01a84007900000000000000000000000000000000000000000000000023fe699420a020140500a00ea20caa09701a8400790"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "769d420a020140540a00ea28caa09c01a8401f90"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "669d420a020140540a00ea28caa09f01a8400790"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "669d420a020140540a00ea28caa09d01a8401790"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "869d430a020140540a00eaa8ca809e8205200b90"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append (single data3 hit3))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 4 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S116.C267
