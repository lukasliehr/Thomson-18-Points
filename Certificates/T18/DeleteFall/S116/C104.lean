import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 238696 through 238703 of forest segment 116 (3 roots,
walk cost 763). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S116.C104
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨14,hex% "1e02284e60d305c4cd385053222c22cee4846503d4d140fe27e689410a021140540a00e208ca825600aa400b900000000000000000000000000000000000000000000000017fe689410a021140540200ea088aa25600aa400f901e8208ce29c706440d585493222c21c610414d5bd2e114805a5689410a021140500a00ea08caa25600aa400b900000000000000000000000000000000000000000000000013fe499410a021140540a00ea08ca825600aa400b901cf3856d4b0d0044441a8a832211629a2581e90906571eaa66e499410a021140540a00e808ca825600aa400b901d050ce1298486c40463d693405138c2f021aa591c96170b08e499410a021140540a00e2a8ca82c2c20520aa800000000000000000000000000000000000000000000000023fe499410a021140540a00e2a8ca8242c20520aa801ee214d161d681c0410354961a3012d210214d73ce520e469c3499410a021140540a00a2a8ca82c2c20520aa800000000000000000000000000000000000000000000000023fe499410a021140540200eaa8ca82c28205202a900000000000000000000000000000000000000000000000023fe499410a021140540200eaa8ca80c2c205202a900000000000000000000000000000000000000000000000013fe499410a021140540200e2a8ca82c2820520aa900000000000000000000000000000000000000000000000023fe499410a021140540200e2a8ca8242c205202a901f050ce111808745a459589342272846f021aa111cb626e09ba499410a021140440a00e2a8ca82c2c20520aa800000000000000000000000000000000000000000000000023fe289410a021140540a00eaa8ca82c0c20520aa80"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "8699410a021140540a00eaa8ca82d28205202b90"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "6699410a021140540a00eaa8ca82c2c20520aa90"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "1699410a021140540a00ea08caa2d600aa400f90"⟩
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
end Thomson18.Deletion.Images.Fall.S116.C104
