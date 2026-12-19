import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 142061 through 142062 of forest segment 69 (2 roots,
walk cost 483). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S069.C004
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨7,hex% "23fe61d430a220140500a00d70141432a812a0017880000000000000000000000000000000000000000000000023fe61d4302220140500a00d70141432a813a0017800000000000000000000000000000000000000000000000023fe61d4302220140500a00d70141430a813a0017800000000000000000000000000000000000000000000000023fe41d430a220140500a00d70141432a812a001788000000000000000000000000000000000000000000000001bfe41d430a220140500a00d70141432a803a0017880000000000000000000000000000000000000000000000023fe41d4302220140500a00d70141432a813a0017800000000000000000000000000000000000000000000000023fe41d4302220140500a00d70141432a8138001788"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "861d470a220140500a00d70141472a8138001f88"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "161d470a220140500a00d70141472a813a001788"⟩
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
end Thomson18.Deletion.Images.Fall.S069.C004
