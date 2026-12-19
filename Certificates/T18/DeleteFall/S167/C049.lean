import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 343946 through 343947 of forest segment 167 (2 roots,
walk cost 98). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S167.C049
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨2,hex% "a7725848b606785001286b5a4ef53402716088b023310014126954302120100540aa0200ecaa00fa15800aac01ca110ed0a0091bd718158620cd1604b0429a0138ef5a62302b6954302120100540aa0200e4aa00fa15800aac0"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "669d4302120100540aa0200ecaa00fa15810aac0769d4302120100540aaaa00ecaa00ba158100a18"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def packets : List Packet := [data0]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  (single data0 hit0)

def current := packets.flatMap Packet.keys
theorem size : current.length = 2 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S167.C049
