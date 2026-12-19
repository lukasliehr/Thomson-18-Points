import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 234871 through 234872 of forest segment 114 (2 roots,
walk cost 110). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S114.C012
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨6,hex% "4a62ca3381e181a29721a429d230bdd02096668191428a759c699410a021140540200eaa80aa3201525002b800000000000000000000000000000000000000000000000023fe699410a021140540200e2a80aa32014a5002b800418a56e2b4cc381ea41203784ac521a470ce95881181ac5da4689410a021140540200eaa80aa320158500ab800000000000000000000000000000000000000000000000023fe689410a021140540200e2a80aa32015a5002b800418a56e2b4cc381ea41203784ac521a470ce95881181a5566f689410a021140540200e2a80aa320158500ab800000000000000000000000000000000000000000000000023fe299410a021140540200eaa80aa32015a5002b80"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "7699410a021140540a00eaa80aa320958500ab884699410a021140540a00eaa80aa32095a5002b88"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def packets : List Packet := [data0]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  (single data0 hit0)

def current := packets.flatMap Packet.keys
theorem size : current.length = 2 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S114.C012
