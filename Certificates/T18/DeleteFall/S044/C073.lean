import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 90879 through 90879 of forest segment 44 (1 roots,
walk cost 104). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S044.C073
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨3,hex% "16a6050049225819ed19dc249ca123e305b446428607324dc5b3198112120108520a40a855455278010d0034180a433c501c40b0b0ed521c9531c121903008af8c16d3a78d8d63198112120108520a40a855455268010d0034180000000000000000000000000000000000000000000000023fe3198112120108520a40a815455278010d003418"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "57198112120108520a40a855555278012d003418"⟩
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
end Thomson18.Deletion.Images.Fall.S044.C073
