import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 238946 through 238967 of forest segment 116 (8 roots,
walk cost 659). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S116.C153
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨5,hex% "23fe69d410a120140540a00eaa08aa0d4001a0017880000000000000000000000000000000000000000000000023fe69d410a120140500a00eaa0caa0d4001a0017880000000000000000000000000000000000000000000000023fe61d4102120140540a00e2a8ca80d401078154080000000000000000000000000000000000000000000000023fe61d4102120140540a00e2a8ca80d401078054080000000000000000000000000000000000000000000000023fe6154102120140540a00eaa8ca80d40107805408"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨4,hex% "769d410a120140540a00eaa8caa0d4000f811c08769d4102120140540a00eaa8caa0d4010b815508869d4102120140540a00eaa8caa0d4000b815d08869d410a120140540a00eaa8caa0d4000b811d08"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "669d4102120140540a00eaa8caa0d4010f815408"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨3,hex% "669d410a120140540a00eaa8caa0d4011a001788869d410a121140540a00eaa88a80d4010f860520769d4102121140540a00eaa8caa0d4010f815400"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 8 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S116.C153
