import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 235085 through 235095 of forest segment 114 (4 roots,
walk cost 750). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S114.C042
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨6,hex% "1c46404a595e1881a349d063b9312bd6c184405408d41a354844990102021148520a40eaa80aa32094aa05540014c081c913c70244ad59cc83214d240716004129d2b7bafb0574990102020148500a40eaa80aa32095aa04558006d500c5125ee61d68884901812881caf510cd6062b13a75c904990102020148440a40eaa80aa32095aa0455801c36402a591e0889a7499053b9312bd6c1848202a066a1684d44890102021148560a40eaa80a826094aa0554001a15c068789c0891853a8c93b969895e203061219aa822b542f4890102021148520a40eaa80aa36094aa0554000af10564034d13c10a70d2c41a03501a4094e98b04f72e2f8514890102020148440a40eaa80aa36095aa045580"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "8499410a021140560a00eaa80aa36095a8010b88"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "74990102021148560a40eaa80aa36095aa055400"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "64990102020148540a40eaa80aa36095aa055580"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "6499410a021140540a00eaa80aa36095aa010788"⟩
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
end Thomson18.Deletion.Images.Fall.S114.C042
