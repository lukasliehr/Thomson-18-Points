import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 209204 through 209256 of forest segment 102 (7 roots,
walk cost 56). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S102.C006
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨0,hex% "0"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨7,hex% "84954712120140540a00e8a842a378014b80550884954712120140540a00e8a842a378001f81580884954712020140540a00e8a842a378016a8055888495451a021140540a00e8a842a37801a4002f888495451a021140540a00e8a842a37801a5002b888495451a021140540a00e8a842a37800ab8185088495451a020140540a00e8a842a37800aa819588"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def packets : List Packet := [data0]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  (single data0 hit0)

def current := packets.flatMap Packet.keys
theorem size : current.length = 7 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S102.C006
