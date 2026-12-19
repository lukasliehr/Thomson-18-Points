import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 238724 through 238727 of forest segment 116 (3 roots,
walk cost 297). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S116.C115
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨6,hex% "17fe699410a021140140a00e288ca8256000b902a480000000000000000000000000000000000000000000000013fe499410a021140140a00ea88ca8256000b902a480000000000000000000000000000000000000000000000023fe499410a021140140a00ea88ca8256000b902a080000000000000000000000000000000000000000000000023fe499410a021140140a00ea80ca8256000b902a480000000000000000000000000000000000000000000000023fe499410a021140140a00ea08ca8256000b902a48200724435b4913bcca4142c444cf5016470ce51258d0c155a76499410a021140140a00e288ca8256000b902a48"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "8699410a021140540a00eaa8caa2c3000790aa10"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "6699410a021140140a00ea88caa2d6000f902a48"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "7699410a021140540a00eaa8caa2d6000f800c18"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 3 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S116.C115
