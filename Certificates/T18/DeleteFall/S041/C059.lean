import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 85453 through 85453 of forest segment 41 (1 roots,
walk cost 346). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S041.C059
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨5,hex% "23fe519050a021100520840a85505536804d080aa800000000000000000000000000000000000000000000000023fe511050a021100520a40a85445536804d080aa801e81b40e344301312b391455222c718812c06b009e74b7c34bf511050a021100520840a85545536824d080aa800000000000000000000000000000000000000000000000023fe511050a021100520840a85545536804d080aa880000000000000000000000000000000000000000000000023fe511050a021100520840a85545536804d080aa80"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "6519050a021100520a40a85545536825d080aa88"⟩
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
end Thomson18.Deletion.Images.Fall.S041.C059
