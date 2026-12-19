import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 173799 through 173801 of forest segment 84 (3 roots,
walk cost 194). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S084.C017
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨6,hex% "23fe699410a021140520a00e82980215421aa8455201cb0a40a79205899a7609033a57128e0c70486428027b6d051861d410a021140420a00e829c82154212a8055200d0589910bd0e3b4aa2006964148335e4024f128c2e58988a7861d410a021140420a00e829c82154212a8055000000000000000000000000000000000000000000000000023fe61d410a021140420a00e029c82154212a80552022222ca7605a070de942a06884a74adc220d806bcd05223941f299410a021140520a00e829c0215421aa8455200000000000000000000000000000000000000000000000023fe21d410a021140420a00e829c82154212a805520"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "669d410a021140520a40e829c0215421aa845520"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨2,hex% "869d4102020140520a00e829caa15421ab815500769d410a021140520a40e829c8215421aa805520"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 3 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S084.C017
