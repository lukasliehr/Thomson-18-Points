import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 195829 through 195842 of forest segment 95 (6 roots,
walk cost 276). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S095.C137
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨5,hex% "23fe495410a222140560a00e8289e00c5423400302804830dcc5b607485402bc910244d531653c10f185d1311e4862495410a222140560a00e8289a0095423c00b0280000000000000000000000000000000000000000000000023fe495410a222140560a00e8289a0095423c00b0201a8344055052271dec58e04704a78906b4c0cf600485377fd02495410a222140560a00e8289a0095423400b0280000000000000000000000000000000000000000000000023fe495410a222140560a00e8289a0095423400a028"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨4,hex% "8495410a223140560a40e8289a00d5423c20a0288495410a222140560240e8289c00d54315027c2074954102222140560a40e8289d00d54155025c2084954102222140560a40e8289f00d54155021c20"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨2,hex% "7495410a223140560a40e8289e00d5423c0030286495410a223140560a40e8289a00d5423c00b028"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 6 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S095.C137
