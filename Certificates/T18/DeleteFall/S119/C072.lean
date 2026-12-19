import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 244721 through 244721 of forest segment 119 (1 roots,
walk cost 77). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S119.C072
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨11,hex% "e9589d0798a8645a41a8013316d29de28222a4906e0047588f689410a022140540a00e2a8ca82ca008780aa08110689315854671de40146c640a7781696c4c81102e50da35a1689410a022140540a00e2a8ca82ca008780aa0010450d3181d8602c41715af62c030a4cf6c548141c521e559af689410a022140540a00e2a8ca82ca0087802a081ae50ccf81c885c5810144932d90894ef0214d125c120fef9ab689410a022140540a00e2a8ca82ca008680aa080000000000000000000000000000000000000000000000023fe689410a022140540a00e2a8ca02ca008780aa080e95c18f718a81c444035413398b135e18222a490e500f3e5b6689410a022140540a00e2a88a82ca008780aa080000000000000000000000000000000000000000000000023fe689410a022140540200e2a8ca82ca008780aa081ae50ccf81c885c5810144932d90894ef0214d125c120ff01ab689410a022140500a00e2a8ca82ca008780aa080e9589d0798a8645a41a8013316d29de28222a4906e007719b5689410a022040540a00e2a8ca82ca008780aa080000000000000000000000000000000000000000000000023fe499410a022140540a00e2a8ca82ca0087802a080000000000000000000000000000000000000000000000023fe499410a022140540a00e2a8ca828a008790aa00"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "6699410a022140540a00eaa8ca82ca008790aa08"⟩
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
end Thomson18.Deletion.Images.Fall.S119.C072
