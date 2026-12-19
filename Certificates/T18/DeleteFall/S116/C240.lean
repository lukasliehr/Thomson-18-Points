import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 239492 through 239492 of forest segment 116 (1 roots,
walk cost 194). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S116.C240
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨8,hex% "23fe69d4102021140540a00e208ca8095c15400aa400000000000000000000000000000000000000000000000023fe68d4102021140540a00ea08ca8095c15400aa400000000000000000000000000000000000000000000000023fe68d4102021140500a00ea08caa095c15400aa400000000000000000000000000000000000000000000000017fe61d4302021140540a00ea08ca8095c15400aa400000000000000000000000000000000000000000000000023fe61d4302021140540a00e808ca8095c15400aa401c0499aa2c43013c68230eb520d16880c7902e58ca74c2f28cc61d4102021140540a00ea08ca8095c15400aa400000000000000000000000000000000000000000000000023fe61d4102021140500a00ea08caa095c15400aa400000000000000000000000000000000000000000000000023fe49d4102021140540a00ea08ca8095c15400aa40"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "169d4302021140540a00ea08caa097c15400aa40"⟩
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
end Thomson18.Deletion.Images.Fall.S116.C240
