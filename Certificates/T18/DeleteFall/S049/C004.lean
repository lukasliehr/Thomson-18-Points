import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 100429 through 100438 of forest segment 49 (5 roots,
walk cost 253). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S049.C004
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨2,hex% "a39a25805e270da82312b6ad2728810091ee60cc85468ace24958312020100500a40a8544552701d15012a800000000000000000000000000000000000000000000000023fe4958312020100500a40a8544552701955012a80"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "5511c112120108500ac0a854455370195505e8008511c112020108500ac0a854455370195505ea00"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨3,hex% "15958312020100500ac0a8544553701d55012a8085958312020100500a80a8544553701d55092a8075118312120108500ac0a854455370195505e008"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 5 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S049.C004
