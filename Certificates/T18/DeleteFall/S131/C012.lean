import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 268869 through 268878 of forest segment 131 (4 roots,
walk cost 180). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S131.C012
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨2,hex% "14c59d03208a9341af885c0198812c1f1435c74ad8a102b94384954312022150540a00c2a8d8081c0170101f8002c2b920110ea32daf8222308c8e2c0c8689277a80b8b2c7c844954312022150540a00c2a8d8081c0170101790"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨3,hex% "7495c312022150540a00c2a8d8489c0150101f907495c312022150540a00c2a8d8489e0150100f908495c312022150540a00c2a8d8481c0170101f90"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "8491c21a022150540a00c2a8d8489e85a0400b90"⟩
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
end Thomson18.Deletion.Images.Fall.S131.C012
