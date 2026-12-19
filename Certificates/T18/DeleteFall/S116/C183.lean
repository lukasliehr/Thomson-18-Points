import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 239238 through 239239 of forest segment 116 (2 roots,
walk cost 574). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S116.C183
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨6,hex% "20d788ee099486440459469345ec81c69021aa1102e595e8dc269d410a021140540a00e2a8ca8042800b9028181cd0acf07a14662405110710317181dc9329a820823795e8dc269d410a021140440a00e8a8ca8052800b9028180000000000000000000000000000000000000000000000023fe69d410a021140440a00e8a8ca8042800b9028180000000000000000000000000000000000000000000000023fe69d410a021140440a00e2a8ca8042800b90281818e2a4110bc8b40943399b0601500c50571c627a4865b7b0a7768d410a021140540a00e2a8ca8042800b90281822e09c0c2ac8f4414648da2899100b14519dc45a4407b7b0a7749d410a021140440a00e8a8ca8052800b902818"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "469d410a021140540a00eaa8caa0d2800b902818"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "769d410a021140540a00eaa8caa0d2002b900518"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 2 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S116.C183
