import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 275810 through 275838 of forest segment 134 (8 roots,
walk cost 255). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S134.C047
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨0,hex% "0"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨4,hex% "749d4302020150540a00caa8daa09c0150101f90849d4302020150540a00caa8daa01d0170101790749d4302020150540a00caa8daa01f0170100790749d4302020150540a00caa8daa01c0170101f90"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨4,hex% "749d430a020150540200caa8da209e000f901528749d430a020150540a00caa8daa09c000b801d18749d420a020150540a00ca28daa09e01a8400f907499420a020150540a00c8a8daa09e07a0400f90"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 8 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S134.C047
