import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 352094 through 352094 of forest segment 171 (1 roots,
walk cost 101). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S171.C012
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨7,hex% "23fe615c302328150000e01d701428254005a00170800a3322e788615a0878152d68d6c038f00988f1152a4466a9b2615c300328150000e01d7014a8254005a0017080000000000000000000000000000000000000000000000023fe614c302328150000e01d7010a8354005a0017080000000000000000000000000000000000000000000000023fe415c302328150000e01d701428354005a0017080000000000000000000000000000000000000000000000023fe415c300328150000e01d7014a8354005a00170818d5aa021940989888385ee3b420845ee410665156c1265e9c4215c300328150000e01d7014a8354005a0017080000000000000000000000000000000000000000000000023fe214c302328150000e01d7014a8354005a001708"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "6615c302328150400e01d7014a8354015a001708"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def packets : List Packet := [data0]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  (single data0 hit0)

def current := packets.flatMap Packet.keys
theorem size : current.length = 1 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S171.C012
