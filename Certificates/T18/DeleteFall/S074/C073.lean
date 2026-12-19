import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 152185 through 152186 of forest segment 74 (2 roots,
walk cost 716). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S074.C073
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨5,hex% "1bfe61d470a021140500a00d70145432a802e0007880000000000000000000000000000000000000000000000017fe61d470a021140500a00d70105432a802c000f880000000000000000000000000000000000000000000000023fe61d470a021140500200d70105432a802c000f88000000000000000000000000000000000000000000000001ffe61d460a021140500a00d70105432a802c000f880000000000000000000000000000000000000000000000023fe21d470a021140500a00d70141472a002c000f88"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "161d470a021140500a00d70145472a812c000f88"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "761d470a021140500a00d70145472a812e000788"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 2 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S074.C073
