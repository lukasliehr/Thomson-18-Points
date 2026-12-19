import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 103313 through 103313 of forest segment 50 (1 roots,
walk cost 40). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S050.C033
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨3,hex% "1091bda4041c7118ab8a82c1a9c968082845062b1e70adbec93711c112020100500ac0a8549054aa84e880aa201ed40d64638c0540228a4a719a2a82da713c090b1c42a1b008c711c112020100500ac0a8549054aa80ea80aa20180714ca7890d38c8b8262108d6f4448c124ed714ca043a408a711c112020100500a40a854d054aa80ea80aa20"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "6711c112020100500ac0a854d054aa85ea80aa20"⟩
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
end Thomson18.Deletion.Images.Fall.S050.C033
