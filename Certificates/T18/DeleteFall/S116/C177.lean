import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 239226 through 239232 of forest segment 116 (5 roots,
walk cost 304). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S116.C177
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨5,hex% "22a409706bcee1a4052182c8b148581b033d2220cee0978c8ce699410a021140540a00ea08ca80d480aa400b8014e489ab344b00bc0821c6c520d0681917904b48c2e3978c51668d410a021140540200ea088aa05680aa400b9012e0adb053c4819c86030b103150689cb8a0c4094e978e20116499410a021140540a00ea08ca80d480aa400b900000000000000000000000000000000000000000000000023fe499410a021140540a00e2a8ca80d20205202b900000000000000000000000000000000000000000000000023fe29d410a021140540a00e808ca805680aa400b90"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨3,hex% "869d410a021140540a00eaa8ca80d68205200b90669d410a021140540a00eaa8ca80d28205202b90769d410a021140540a00ea88caa0d7002a400790"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "869d410a021140540a00ea088a80d7c0aa460520"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "169d410a021140540a00ea08caa0d680aa400b90"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 5 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S116.C177
