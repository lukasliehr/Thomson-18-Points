import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 214776 through 214776 of forest segment 104 (1 roots,
walk cost 160). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S104.C182
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨3,hex% "23fe499450a021140540200e8a88a8243c48520aa002216ac1053083408c53b92f8b0027a9cb09c6522506835ea5c4489450a021140540a00e8a88a8243c48520aa0000000000000000000000000000000000000000010aa8207c3ff489450a021140540200e8a88a8243c48520aa00"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "4499450a021140540a00e8a88a82c3c68520aa10"⟩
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
end Thomson18.Deletion.Images.Fall.S104.C182
