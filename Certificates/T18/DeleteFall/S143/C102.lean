import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 294781 through 294784 of forest segment 143 (4 roots,
walk cost 300). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S143.C102
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨4,hex% "17fe495411a022150540a00d02035825426584007a00000000000000000000000000000000000000000000000023fe495411a022150540a00d0203482542658400ba00000000000000000000000000000000000000000000000023fe495411a020150540a00d02035825426584007a00000000000000000000000000000000000000000000000023fe495410a022150540a00d02035825426584007a0"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "6495411a023150540a00d020348254265a402fa0"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨3,hex% "8495411a023150540a00d12035f254221a4050486495411a023150540a00d020358254265a400fa08495411a023150540a00d02035a254265a400ba0"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 4 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S143.C102
