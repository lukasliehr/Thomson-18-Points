import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 90587 through 90587 of forest segment 44 (1 roots,
walk cost 305). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S044.C031
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨3,hex% "163131cf440f1328244940d4298d03a261ad271120f287201217198312120108500a40a05450122a85a100aaa01c34c500230ef33602584aa71511328607b5270ae04131a61ab7198312120108500a40885510122a85a100aaa01a33820f23a2b430c2504a94b58a8990301de50ae0413ae19b87198312120108500840a85510122a85a100aaa0"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "57198312120108520a40a85550122a85a110aaa0"⟩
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
end Thomson18.Deletion.Images.Fall.S044.C031
