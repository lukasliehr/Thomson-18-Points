import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 412377 through 412404 of forest segment 201 (9 roots,
walk cost 1672). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S201.C002
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨8,hex% "170700c4634b153d2740861440cf52e2728c8d4b0220396c468699410a028100400f15281dc0105521a8011f00000000000000000000000000000000000000000000000001ffe68d4302128100400f15001dc01540215700aa500000000000000000000000000000000000000000000000023fe68d4302120100400f15201dc01540215700aa100000000000000000000000000000000000000000000000023fe68d0302120100400f15201dc01540215700aa500000000000000000000000000000000000000000000000023fe68d0302120100400f15201dc01540215700aa100c78a564634ae0bc101206a790c852da070a114b0233956c468689410a028100400f15281dc0105525a8011f000000000000000000000000000000000000000000000000023fe61d4302120100400f15201dc01540215700aa100000000000000000000000000000000000000000000000023fe61d4302120100400f15201dc01500215700aa10"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "669d430a128100400f15201dc01541211f00aa10"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "769d4302128100400f15201dc01541215f00aa10"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "669d4302128100400f15201dc01540215f00aa50"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "6699410a128100400f15281dc0115525a8011f00"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨3,hex% "769d410a029100400f15281dc0115521a8010f087699410a029100400f15281dc0115525a8010f087699410a028100400f15281dc0115525a8011f08"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "769d4302128100400f15281dc01155200f015c08"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "769d4302128100400f15281dc01155210f015408"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append (single data6 hit6)))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 9 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S201.C002
