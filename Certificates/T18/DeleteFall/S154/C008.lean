import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 315623 through 315643 of forest segment 154 (10 roots,
walk cost 353). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S154.C008
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨1,hex% "141311d14bcb002c671310d6214d008d15848f4b8a381fdbc3169d450a020100540a8aa00e8aa04a8190102a50"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨5,hex% "769d450a020100540a8aa00ecaa09d01a0101750869d450a020100540a8aa00ecaa05f0190100750769d450a020100540a8aa00ecaa05e0190100f50869d450a020100540a8aa00ecaa05a8190102b50869d450a021100540a8aa00ecaa0d70007400618"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨4,hex% "869d450a020100540a8aa00ecaa09a01a0102f50769d450a020100540a8aa00ecaa09e01a0100f50869d450a020100540a8aa00ecaa09f01a0100750769d450a020100540a8aa00ecaa09c01a0101f50"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "769d450a020100540a88200ecaa0da002ac02f50"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 10 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S154.C008
