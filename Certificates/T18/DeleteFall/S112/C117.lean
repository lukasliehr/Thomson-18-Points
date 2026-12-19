import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 229906 through 229908 of forest segment 112 (2 roots,
walk cost 192). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S112.C117
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨5,hex% "13fe69d430a020140500a00eaa1ca809c000a101788085329035818169e2f72602284833a56e134cf845804280504f69d430a020140500a00eaa18aa09c000a101788000000000000000000000000000000000000000000000001ffe69d430a020140500a00eaa18aa094001a1017881f0498916adca40ce01142c642295814879cae134c3093eb07369d430a020140500a00caa98aa094001a1017881f18048d730cb3a9034804583e2b62906194e9034817088493929d430a020140500a00eaa1ca809c000a101788"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "869d430a020140500a00eaa9caa09c0017900a18"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "669d430a020140500a00eaa9caa09c001a101788"⟩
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
end Thomson18.Deletion.Images.Fall.S112.C117
