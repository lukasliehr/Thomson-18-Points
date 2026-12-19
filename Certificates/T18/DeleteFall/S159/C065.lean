import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 327653 through 327653 of forest segment 159 (1 roots,
walk cost 107). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S159.C065
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨3,hex% "13fe5918112021140520a8aa8549c10d504540504080000000000000000000000000000000000000000000000023fe5910112021140520a8aa854dc00d504540504080206290e3c4501bc8b324ad520cc03c8e13563094e98c09f0701918112021140520a8aa854dc10d50454050408"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "65958112021148520a8aa854dc10d50454050408"⟩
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
end Thomson18.Deletion.Images.Fall.S159.C065
