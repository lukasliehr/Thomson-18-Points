import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 321219 through 321235 of forest segment 156 (4 roots,
walk cost 155). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S156.C108
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨2,hex% "11108da783166489402bc8e82c406a9253c588185c6790490c6491410a023108540a8aa00e9e02d400074230200000000000000000000000000000000000000000000000023fe491410a021108540a8aa00e9e02d40007423420"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨3,hex% "84910502022100560a8aa40e9e02d525550234207491450a023100540a8aa00e9e02d501075234205491450a023108540a8aa00e9e02d50107423420"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "8491450202210056028aa40ede82d52151021508"⟩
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
end Thomson18.Deletion.Images.Fall.S156.C108
