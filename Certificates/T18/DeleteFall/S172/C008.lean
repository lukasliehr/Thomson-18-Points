import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 352952 through 352954 of forest segment 172 (3 roots,
walk cost 86). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S172.C008
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨5,hex% "1bfe6150302128140400e01d701ca851506a011570008d32202004654b1515b9e723422818653b80f4452c52fd44776150302128140400e01d701ca811506a01157000eb2a62010466431d06a9e46902519a0271e287812b532ec8486150302128140400e01d7014a851506a011570012d3960018888539717998123466804a78a1e27256a0334951f6150302128140400e01d7014a811506a01157000e42c50c699c1782031292b714e95b0020b62a7c08341b2e8426150302128140400e01d700ca851506a0115700"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨3,hex% "86150302128148400e01d701ca851506a011574086154302128148400e01d701ca851506a011570076150302128140400e01d701ca851506a0115f40"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def packets : List Packet := [data0]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  (single data0 hit0)

def current := packets.flatMap Packet.keys
theorem size : current.length = 3 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S172.C008
