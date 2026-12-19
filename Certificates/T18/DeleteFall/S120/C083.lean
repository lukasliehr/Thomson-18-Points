import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 246566 through 246570 of forest segment 120 (4 roots,
walk cost 960). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S120.C083
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨13,hex% "23fe49d430a022140540a00ea089a809c802a400b8012b43ca3110ea83226685c029dc119a088bd246a98b1009941a49d430a022140540a00e8089a809e80aa400b800614b0c4502027a22772da52a4e30b84b7988d0322882809cae49d430a022140540a00e8089a809c80aa400b800000000000000000000000000000000000000000000000013fe49d430a022140540a00e8089a809a80aa400b9004643ca0185277322b6aa04285c7198824bd1068171530ce05949d430a022140540a00e8089a808e80aa400b900000000000000000000000000000000000000000000000023fe49d430a022140540a00e8089a808e80aa400b800000000000000000000000000000000000000000000000023fe49d430a022140540a00e8089a808c80aa400b900000000000000000000000000000000000000000000000023fe49d430a022140540a00e8089a808680aa400b9020a321d163ceb094440246d6454d02d101392f3102538c704f949d430a022140540200e8089a809e80aa400b8018a321f16c0eb094440246e629a05c5101392f3102538c700f949d430a022140540200e8089a809a80aa400b900000000000000000000000000000000000000000000000023fe49d430a022140540200e8089a808e80aa400b900000000000000000000000000000000000000000000000023fe49d420a022140540a00e8089a809e80aa400b800000000000000000000000000000000000000000000000023fe49d410a022140540a00e8089a809a80aa400b90"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "749d420a022140540a00ea28da809c01a8401f90"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "749d420a022140540a00ea28da809f01a8400790"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "749d420a022140540a00ea28da809d01a8401790"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "649d430a022140540a00ea08da809e80aa400b90"⟩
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
end Thomson18.Deletion.Images.Fall.S120.C083
